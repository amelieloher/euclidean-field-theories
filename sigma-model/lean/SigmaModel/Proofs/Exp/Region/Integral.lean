module

public import SigmaModel.Proofs.Exp.Region.Gaussian

/-!
# Comparing the nested integrals for RegionFree (L1505–L1506)

The guard, auxiliary draw set and fixed area-spin law are shared. The
comparison then uses only the marginal of the free Gaussian coordinates.
-/

public section

namespace SigmaModel.ExpRegion

open MeasureTheory Bg Classical
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
  [AddCommGroup G'] (X : StepOn 𝕜 n G G')

/-- Relabeling equal finite sets in the sum of fixed-spin integrals. -/
private theorem sum_integral_transport {F F' : Finset G} {D D' : Finset G'}
    (hF : F = F') (hD : D = D') (f : (D → Option X.g.block) → Config F n → 𝕜)
    (g : (D' → Option X.g.block) → Config F' n → 𝕜)
    (he : ∀ σ η, f (fun Y => σ ⟨Y.val,hD ▸ Y.property⟩)
      (fun x => η ⟨x.val,hF ▸ x.property⟩) = g σ η) :
    (∑ σ, ∫ η, f σ η ∂productUnif F n) =
      ∑ σ, ∫ η, g σ η ∂productUnif F' n := by
  classical
  subst F'
  subst D'
  apply Finset.sum_congr rfl
  intro σ _
  exact integral_congr_ae (Filter.Eventually.of_forall fun η => he σ η)

/-- The auxiliary choice function agrees after transporting equal draw sets. -/
theorem choice_transport (B S : Finset G') (m : Finset (Mark G G'))
    (h : X.drawn B m = X.drawn S m) (σ : X.drawn S m → Option X.g.block) :
    X.choice B m (fun Y => σ ⟨Y.val,h ▸ Y.property⟩) = X.choice S m σ := by
  classical
  funext Y
  by_cases hb : Y ∈ X.drawn B m
  · have hs : Y ∈ X.drawn S m := h ▸ hb
    simp only [StepOn.choice,dite_eq_left hb,dite_eq_left hs]
  · have hs : Y ∉ X.drawn S m := fun hs => hb (h.symm ▸ hs)
    simp only [StepOn.choice,dite_eq_right hb,dite_eq_right hs]

/-- Any chosen lattice offset belongs to the block. -/
theorem choice_in_block (S : Finset G') (m : Finset (Mark G G'))
    (σ : X.drawn S m → Option X.g.block) (Y : G') (k : Lattice)
    (hk : X.choice S m σ Y = some k) : k ∈ X.g.block := by
  classical
  unfold StepOn.choice at hk
  split at hk
  · rename_i hy
    cases hσ : σ ⟨Y,hy⟩ with
    | none => simp [hσ] at hk
    | some x =>
      simp only [hσ,Option.map_some,Option.some.injEq] at hk
      exact hk ▸ x.property
  · simp at hk

/-- Pass the regional read equality through the fixed-spin, draw and Gaussian integrations. -/
theorem weight_eq_of_reads (B S U : Finset G') (C : Finset (StepLabel G G'))
    (V : Config G' n)
    (hFixed : X.fixed B (StepOn.patternOf C) = X.fixed S (StepOn.patternOf C))
    (hDrawn : X.drawn B (StepOn.patternOf C) = X.drawn S (StepOn.patternOf C))
    (hP : (X.matC B (StepOn.patternOf C)).PosSemidef)
    (hQ : (X.matC S (StepOn.patternOf C)).PosSemidef)
    (hRegion : ∀ x ∈ X.sites U,
      (x ∈ X.free B (StepOn.patternOf C) ↔ x ∈ X.free S (StepOn.patternOf C)) ∧
      ∀ q, X.mu ⟨B,StepOn.patternOf C,V,q⟩ x =
        X.mu ⟨S,StepOn.patternOf C,V,q⟩ x)
    (hCov : ∀ x ∈ X.sites U, ∀ y ∈ X.sites U,
      X.covK B (StepOn.patternOf C) x y = X.covK S (StepOn.patternOf C) x y)
    (hRead : ∀ A : G' → Option Lattice, (∀ Y k, A Y = some k → k ∈ X.g.block) →
      ∀ q q', (∀ x ∈ X.sites U, q x = q' x) →
      X.integrand B C V A q = X.integrand S C V A q')
    (hMeas : X.GoodOutput C V → ∀ (A : G' → Option Lattice)
      (η : Config (X.fixed S (StepOn.patternOf C)) n), Measurable
      (fun Z => X.integrand S C V A (X.sample S (StepOn.patternOf C) V η Z))) :
    X.weightIn B C V = X.weightIn S C V := by
  classical
  unfold StepOn.weightIn
  split_ifs with hg
  · let m := StepOn.patternOf C
    let f (σ : X.drawn B m → Option X.g.block) (η : Config (X.fixed B m) n) :=
      ∫ Z, X.integrand B C V (X.choice B m σ) (X.sample B m V η Z) ∂X.noise n B m
    let g (σ : X.drawn S m → Option X.g.block) (η : Config (X.fixed S m) n) :=
      ∫ Z, X.integrand S C V (X.choice S m σ) (X.sample S m V η Z) ∂X.noise n S m
    change (∑ σ, ∫ η, f σ η ∂productUnif (X.fixed B m) n) =
      ∑ σ, ∫ η, g σ η ∂productUnif (X.fixed S m) n
    apply sum_integral_transport X hFixed hDrawn f g
    intro σ η
    unfold f g
    rw [choice_transport X B S m hDrawn σ]
    let A := X.choice S m σ
    have hm := hMeas hg A
    have hA : ∀ Y k, A Y = some k → k ∈ X.g.block :=
      choice_in_block X S m σ
    exact sampled_integral_eq X B S U C V A hFixed hP hQ hRegion hCov
      (hRead A hA) hm η
  · rfl

end SigmaModel.ExpRegion
