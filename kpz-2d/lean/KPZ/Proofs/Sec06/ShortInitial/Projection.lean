module

public import KPZ.Proofs.Sec06.ShortInitial.ProductTests
import KPZ.Proofs.Sec06.ShortInitial.FreeRatio
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-! Projection and determination of the weighted marginals by rectangle tests. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.ShortInitial

variable {l : ℝ≥0∞} {m : ℕ}

public theorem proj_data (hl : 1 ≤ l) (m : ℕ) :
    Measurable (projectPositions (n := m) l) ∧
    IsPeriodicTest l (projectPositions (n := m) l) ∧
    ∀ (X : Fin m → Plane) i, X i - projectPositions l X i ∈ lattice l := by
  rcases eq_or_lt_of_le (le_top : l ≤ ⊤) with rfl | hlt
  · have he : projectPositions (n := m) ⊤ = id := by
      funext X i
      simp [projectPositions, torusRepresentative]
    rw [he]
    refine ⟨measurable_id, ?_, ?_⟩
    · intro β hβ X
      funext i
      obtain ⟨u, hu⟩ := hβ i
      simp [← hu]
    · intro X i
      exact ⟨0, by simp⟩
  · have hp := Foundations.projectedPositionVariation.1 l hl hlt m
    exact ⟨hp.1, hp.2.2.1, hp.2.2.2.1⟩

public theorem periodic_project (hl : 1 ≤ l) {E : Type*} {f : (Fin m → Plane) → E}
    (hp : IsPeriodicTest l f) (X : Fin m → Plane) : f (projectPositions l X) = f X := by
  have he := hp (X - projectPositions l X) ((proj_data hl m).2.2 X) (projectPositions l X)
  rw [add_sub_cancel] at he
  exact he.symm

public theorem project_integral (hl : 1 ≤ l) (ν : PositionMeasures m)
    {f : (Fin m → Plane) → ℝ} (hf : Measurable f) {M : ℝ} (hb : ∀ X, |f X| ≤ M) :
    integrateSigned (ν.map (projectPositions l)) f =
      integrateSigned ν (fun X => f (projectPositions l X)) := by
  have hm := (proj_data hl m).1
  unfold integrateSigned
  rw [VectorMeasure.integral_map hm hf.aestronglyMeasurable
    (signed_bounded ν (hf.comp hm) (fun X => hb _))]

public theorem signed_indicator (ν : PositionMeasures m) (S : Set (Fin m → Plane))
    (hS : MeasurableSet S) :
    integrateSigned ν (S.indicator (fun _ => 1)) = ν S := by
  let : IsFiniteMeasure ν.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  unfold integrateSigned
  rw [VectorMeasure.integral_indicator_const 1 hS]
  simp

public theorem signed_ext {ν ρ : PositionMeasures m} (h : ∀ f : (Fin m → Plane) → ℝ,
    Measurable f → (∀ X, |f X| ≤ 1) → integrateSigned ν f = integrateSigned ρ f) : ν = ρ := by
  ext S hS
  rw [← signed_indicator ν S hS, ← signed_indicator ρ S hS]
  exact h _ (measurable_const.indicator hS) fun X => by
    by_cases hx : X ∈ S <;> simp [hx]

public theorem weight_periodic (a : ObservationShape) (s : ℕ) (hl : 1 ≤ l)
    {T : ℝ} (hT : T ∈ Icc 0 1) : IsPeriodicTest l (weight a s l T) := by
  intro β hβ X
  simp only [weight, Pi.add_apply, fun i => ratio_periodic hl hT (β i) (hβ i) (X i)]

public theorem assemble_projected (a : ObservationShape) (k : ℕ) (hl : 1 ≤ l)
    {T : ℝ} (hT : T ∈ Icc 0 1) (ν : ∀ s, PositionMeasures (augmented a s).positions)
    (hν : ∀ s ∈ terms a k, IsProjectedMeasure l (ν s)) :
    IsProjectedMeasure l (assemble a k l T ν) := by
  apply Expansion.projected_sum
  intro s hs
  apply Expansion.projected_smul
  apply signed_ext
  intro f hf hb
  have hm := (proj_data hl a.positions).1
  rw [project_integral hl _ hf hb, (marginal_spec a s hl T _).1 (fun X => f (projectPositions l X)) (hf.comp hm)
    ⟨1, fun X => hb _⟩, (marginal_spec a s hl T _).1 f hf ⟨1, hb⟩]
  let g := fun X => weight a s l T X * f (forget a s X)
  have hg : Measurable g := (weight_measurable a s l T).mul (hf.comp (measurable_forget a s))
  have hbg (X) : |g X| ≤ 2 ^ a.positions := by
    unfold g
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (weight_bound a s hl T X)
  have he := project_integral hl (ν s) hg hbg
  rw [hν s hs] at he
  simp only [g, periodic_project hl (weight_periodic a s hl hT)] at he
  exact he.symm

public theorem rectangle_ext {ν ρ : PositionMeasures m}
    (h : ∀ f : Fin m → Plane → ℝ, (∀ i, Measurable (f i) ∧ ∀ x, |f i x| ≤ 1) →
      integrateSigned ν (fun X => ∏ i, f i (X i)) =
        integrateSigned ρ (fun X => ∏ i, f i (X i))) : ν = ρ := by
  have he (S : Fin m → Set Plane) (hs : ∀ i, MeasurableSet (S i)) :
      ν (univ.pi S) = ρ (univ.pi S) := by
    have hm : MeasurableSet (univ.pi S) := MeasurableSet.univ_pi hs
    let f (i : Fin m) := (S i).indicator (fun _ => (1 : ℝ))
    have hi : (univ.pi S).indicator (fun _ => (1 : ℝ)) =
        fun X => ∏ i, f i (X i) := by
      funext X
      by_cases hx : X ∈ univ.pi S
      · rw [indicator_of_mem hx]
        exact (Finset.prod_eq_one fun i _ => indicator_of_mem (hx i (mem_univ i)) _).symm
      · rw [indicator_of_notMem hx]
        simp only [mem_pi, mem_univ, forall_const] at hx
        obtain ⟨i, hi⟩ := not_forall.mp hx
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
    rw [← signed_indicator ν _ hm, ← signed_indicator ρ _ hm, hi]
    exact h f fun i => ⟨measurable_const.indicator (hs i),
      fun x => by by_cases hx : x ∈ S i <;> simp [f, hx]⟩
  apply VectorMeasure.ext_of_generateFrom _ _ generateFrom_pi.symm isPiSystem_pi
  · simpa using he (fun _ => univ) (fun _ => MeasurableSet.univ)
  · rintro _ ⟨S, hS, rfl⟩
    exact he S fun i => hS i (mem_univ i)

end KPZ.ShortInitial
