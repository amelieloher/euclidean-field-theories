module

public import SigmaModel.Proofs.Exp.IntegralBase.Outer
public import SigmaModel.Proofs.Exp.IntegralBase.Freeze

/-! The fixed-spin integral uses finitely many output blocks, L1487–L1491. -/

public section

namespace SigmaModel.IntegralBase

open Filter MeasureTheory
open scoped Matrix

open Classical in
@[expose] noncomputable def extendConfig {G : Type} {n : ℕ}
    (B : Finset G) (base : Config G n) (V : Config B n) : Config G n :=
  fun y => if h : y ∈ B then V ⟨y,h⟩ else base y

open Classical in
@[expose] noncomputable def extendDirections {G : Type} {n j : ℕ}
    (B : Finset G) (A : Fin j → B → Skew n) : Fin j → G → Skew n :=
  fun i y => if h : y ∈ B then A i ⟨y,h⟩ else 0

theorem extend_rotate {G : Type} {n j : ℕ} (B : Finset G) (base : Config G n)
    (V : Config B n) (A : Fin j → B → Skew n) (z : Fin j → ℝ) :
    extendConfig B base (rotateSpins A z V) =
      rotateSpins (extendDirections B A) z (extendConfig B base V) := by
  classical
  funext y
  by_cases hy : y ∈ B
  · simp [extendConfig,extendDirections,hy,rotateSpins]
  · simp [extendConfig,extendDirections,hy,rotateSpins,skewRot]

theorem extend_unit {G : Type} {n j : ℕ} (B : Finset G) (A : Fin j → B → Skew n)
    {u : ℝ} (hu : 0 ≤ u)
    (hA : ∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      u * ‖v‖) :
    ∀ i y v, ‖Matrix.toEuclideanLin (extendDirections B A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      u * ‖v‖ := by
  classical
  intro i y v
  by_cases hy : y ∈ B
  · simpa [extendDirections,hy] using hA i ⟨y,hy⟩ v
  · simp [extendDirections,hy,mul_nonneg hu]

theorem integral_jet_local {G Ω 𝕜 : Type} [MeasurableSpace Ω] [RCLike 𝕜]
    {n r : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u N : ℝ) (hu : 0 < u) (hN : 0 ≤ N)
    (B : Finset G) (base : Config G n) (f : Ω → Config G n → 𝕜)
    (Good : Config G n → Prop)
    (hgood : ∀ j (A : Fin j → G → Skew n), ∀ᶠ z in nhds 0, Good (rotateSpins A z base))
    (h : ∀ V, Good V → ∀ η, JetAt r u (f η) V N)
    (hmeas : ∀ V, Good V → Measurable fun η => f η V)
    (hlocal : ∀ η, DependsOn (f η) (B : Set G)) :
    JetAt r u (fun V => ∫ η, f η V ∂μ) base N := by
  classical
  let V₀ : Config B n := fun x => base x
  have hV : extendConfig B base V₀ = base := by
    funext y
    by_cases hy : y ∈ B <;> simp [extendConfig,V₀,hy]
  let F := fun η (V : Config B n) => f η (extendConfig B base V)
  let GS := fun V : Config B n => Good (extendConfig B base V)
  have hGS (j : ℕ) (A : Fin j → B → Skew n) :
      ∀ᶠ z in nhds 0, GS (rotateSpins A z V₀) := by
    simp only [GS,extend_rotate,hV]
    exact hgood j (extendDirections B A)
  have hF (V : Config B n) (hV : GS V) (η : Ω) : JetAt r u (F η) V N := by
    have H := h (extendConfig B base V) hV η
    refine ⟨fun j A => ?_,fun j hj A hA => ?_⟩
    · simpa only [F,extend_rotate] using H.1 j (extendDirections B A)
    · simpa only [F,extend_rotate] using H.2 j hj (extendDirections B A)
        (extend_unit B A hu.le hA)
  have H := integral_jet μ u N hu hN V₀ F GS hGS hF (fun V hV => hmeas _ hV)
  have he (j : ℕ) (A : Fin j → G → Skew n) :
      (fun z => ∫ η, f η (rotateSpins A z base) ∂μ) =
        fun z => ∫ η, F η (rotateSpins (fun (i : Fin j) (x : B) => A i x) z V₀) ∂μ := by
    funext z
    apply integral_congr_ae
    filter_upwards with η
    apply hlocal η
    intro y hy
    have hy' : y ∈ B := hy
    simp [extendConfig,hy',rotateSpins,V₀]
  refine ⟨fun j A => ?_,fun j hj A hA => ?_⟩
  · rw [he j A]
    exact H.1 j (fun i x => A i x)
  · rw [he j A]
    exact H.2 j hj (fun i x => A i x) (fun i x v => hA i x v)

end SigmaModel.IntegralBase

