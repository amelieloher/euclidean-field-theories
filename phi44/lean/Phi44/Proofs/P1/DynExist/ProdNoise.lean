module

public import Phi44.Proofs.P1.DynExist.ProdLift
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic

/-!
# The noise, the laws and the independences on the product space
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Phi44.Proofs.DynExist

variable {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U] {P : Measure Ω} {ρ : Measure U}
  [IsProbabilityMeasure ρ]

theorem hasLaw_comp_fst {β : Type*} [MeasurableSpace β] {X : Ω → β} {μ : Measure β} [SFinite P]
    (h : ProbabilityTheory.HasLaw X μ P) : ProbabilityTheory.HasLaw (fun q : Ω × U => X q.1) μ (P.prod ρ) := by
  have hq : Measure.QuasiMeasurePreserving (Prod.fst : Ω × U → Ω) (P.prod ρ) P :=
    Measure.quasiMeasurePreserving_fst
  refine ⟨h.aemeasurable.comp_quasiMeasurePreserving hq, ?_⟩
  have h1 : (P.prod ρ).map Prod.fst = P := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have h2 := AEMeasurable.map_map_of_aemeasurable (μ := P.prod ρ) (f := Prod.fst) (g := X)
    (by rw [h1]; exact h.aemeasurable) measurable_fst.aemeasurable
  rw [Function.comp_def] at h2
  rw [← h2, h1, h.map_eq]

theorem IsWhiteNoise.comp_fst {T : Type*} [MeasurableSpace T] {ν : Measure T} {ξ : (T → ℝ) → Ω → ℝ} [SFinite P]
    (h : IsWhiteNoise ν ξ P) : IsWhiteNoise ν (fun f (q : Ω × U) => ξ f q.1) (P.prod ρ) where
  hasLaw f hf := hasLaw_comp_fst (h.hasLaw f hf)
  linear a f k hf hk := by
    have hq : Measure.QuasiMeasurePreserving (Prod.fst : Ω × U → Ω) (P.prod ρ) P :=
      Measure.quasiMeasurePreserving_fst
    exact hq.ae_eq_comp (h.linear a f k hf hk)

theorem indepFun_comp_fst {β B : Type*} [MeasurableSpace β] [MeasurableSpace B] [IsProbabilityMeasure P]
    {X : Ω → β} {N : Ω → B} (h : IndepFun X N P) :
    IndepFun (fun q : Ω × U => X q.1) (fun q : Ω × U => N q.1) (P.prod ρ) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s t hs ht
  have e : (fun q : Ω × U => X q.1) ⁻¹' s ∩ (fun q : Ω × U => N q.1) ⁻¹' t = Prod.fst ⁻¹' (X ⁻¹' s ∩ N ⁻¹' t) := by
    ext; simp
  have e1 : (fun q : Ω × U => X q.1) ⁻¹' s = Prod.fst ⁻¹' (X ⁻¹' s) := rfl
  have e2 : (fun q : Ω × U => N q.1) ⁻¹' t = Prod.fst ⁻¹' (N ⁻¹' t) := rfl
  rw [e, e1, e2, prod_preimage_fst, prod_preimage_fst, prod_preimage_fst]
  exact h s t hs ht

/-- A measurable function of `(φ₀, u)` is independent of the lifted noise if `φ₀` is independent of the noise. -/
theorem indepFun_coupled {A Y B : Type*} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace B]
    [IsProbabilityMeasure P] {φ₀ : Ω → A} (hφ : Measurable φ₀) {N : Ω → B} (h : IndepFun φ₀ N P)
    {G : A × U → Y} (hG : Measurable G) :
    IndepFun (fun q : Ω × U => G (φ₀ q.1, q.2)) (fun q : Ω × U => N q.1) (P.prod ρ) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s t hs ht
  set T : Set (Ω × U) := (fun q : Ω × U => G (φ₀ q.1, q.2)) ⁻¹' s with hT
  have hTm : MeasurableSet T := (hG.comp (hφ.comp measurable_fst |>.prodMk measurable_snd)) hs
  have e : T ∩ (fun q : Ω × U => N q.1) ⁻¹' t = T ∩ Prod.fst ⁻¹' (N ⁻¹' t) := rfl
  rw [e, prod_inter_fst hTm, show (fun q : Ω × U => N q.1) ⁻¹' t = Prod.fst ⁻¹' (N ⁻¹' t) from rfl,
    prod_preimage_fst, Measure.prod_apply_symm hTm, ← lintegral_mul_const' _ _ (measure_ne_top _ _)]
  refine lintegral_congr fun u => ?_
  have : (fun ω => (ω, u)) ⁻¹' T = φ₀ ⁻¹' ((fun a => G (a, u)) ⁻¹' s) := rfl
  rw [this]
  exact h _ t (hG.comp (measurable_id.prodMk measurable_const) hs) ht

end Phi44.Proofs.DynExist
