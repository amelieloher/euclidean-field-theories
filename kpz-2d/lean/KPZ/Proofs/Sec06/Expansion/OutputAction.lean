module

public import KPZ.Proofs.Sec06.Futures.Operators
import KPZ.Proofs.Sec06.OneStep.Projected
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-! Block tests identify the two-future operators on all measurable
periodic tests, as used in Step 4 of the proof of Theorem 6.4. -/

open MeasureTheory MeasurableSpace Set
open scoped ENNReal

namespace KPZ.Expansion

open Foundations Futures Trial

private theorem productTest_unit {l : ℝ≥0∞} {m : ℕ} (f : Fin m → Plane → ℝ)
    (hf : ∀ i, Measurable (f i)) (hp : ∀ i, IsPeriodic l (f i))
    (hB : ∀ i x, |f i x| ≤ 1) :
    (fun X => ∏ i, f i (X i)) ∈ unitTests l m := by
  refine ⟨Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i), ?_, ?_⟩
  · intro β hβ X
    exact Finset.prod_congr rfl fun i _ => hp i (β i) (hβ i) (X i)
  · intro X
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => hB i (X i))

private theorem productTest_eq_blockTest {n₀ n₁ n₂ : ℕ}
    (f : Fin (n₀+n₁+n₂) → Plane → ℝ) :
    (fun X => ∏ i, f i (X i)) = blockTest
      (fun X => ∏ i : Fin n₀, f ((i.castAdd n₁).castAdd n₂) (X i))
      (fun X => ∏ i : Fin n₁, f ((i.natAdd n₀).castAdd n₂) (X i))
      (fun X => ∏ i : Fin n₂, f (i.natAdd (n₀+n₁)) (X i)) := by
  funext X
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  unfold blockTest
  congr 1
  congr 1
  exact Finset.prod_congr rfl fun i _ => congrArg (fun j => f ((i.castAdd n₁).castAdd n₂) (X j))
    (Fin.ext (by simp))

/-- Two projected output measures are identical when their three-block
periodic test integrals agree. -/
public theorem projected_ext_blockTest {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {n₀ n₁ n₂ : ℕ} {ν ρ : PositionMeasures (n₀+n₁+n₂)}
    (hν : IsProjectedMeasure l ν) (hρ : IsProjectedMeasure l ρ)
    (htest : ∀ f₀ ∈ unitTests l n₀, ∀ f₁ ∈ unitTests l n₁, ∀ f₂ ∈ unitTests l n₂,
      integrateSigned ν (blockTest f₀ f₁ f₂) = integrateSigned ρ (blockTest f₀ f₁ f₂)) :
    ν = ρ := by
  classical
  let m := n₀+n₁+n₂
  let C : Set (Set (Fin m → Plane)) := Set.pi univ '' Set.pi univ (fun _ => {S | MeasurableSet S})
  have hbox (S : Fin m → Set Plane) (hS : ∀ i, MeasurableSet (S i)) :
      ν (univ.pi S) = ρ (univ.pi S) := by
    let π := projectPositions l (n := m)
    let π₁ := torusRepresentative l
    have hπ := (projectedPositionVariation.1 l hl hlt m).1
    have hp₁ : Measurable π₁ := by
      have hh := (projectedPositionVariation.1 l hl hlt 1).1.comp
        (measurable_pi_iff.mpr (fun _ => measurable_id : ∀ i : Fin 1,
          Measurable (fun x : Plane => (fun _ : Fin 1 => x) i)))
      exact (measurable_pi_apply (0 : Fin 1)).comp hh
    have hper (x β : Plane) (hβ : β ∈ lattice l) : π₁ (x+β) = π₁ x := by
      have hh := (projectedPositionVariation.1 l hl hlt 1).2.2.1
        (fun _ => β) (fun _ => hβ) (fun _ => x)
      exact congrFun hh (0 : Fin 1)
    let f (i : Fin m) : Plane → ℝ := (π₁ ⁻¹' S i).indicator (fun _ => 1)
    have hfm (i : Fin m) : Measurable (f i) := measurable_one.indicator (hp₁ (hS i))
    have hfp (i : Fin m) : IsPeriodic l (f i) := by
      intro β hβ x
      simp only [f, Set.indicator, Set.mem_preimage, hper x β hβ]
    have hfb (i : Fin m) (x : Plane) : |f i x| ≤ 1 := by
      by_cases h : x ∈ π₁ ⁻¹' S i
      · simp only [f, indicator_of_mem h, abs_one, le_refl]
      · simp only [f, indicator_of_notMem h, abs_zero, zero_le_one]
    let e₀ (i : Fin n₀) := (i.castAdd n₁).castAdd n₂
    let e₁ (i : Fin n₁) := (i.natAdd n₀).castAdd n₂
    let e₂ (i : Fin n₂) := i.natAdd (n₀+n₁)
    have hunit {r : ℕ} (e : Fin r → Fin m) :=
      productTest_unit (l := l) (fun i => f (e i))
        (fun i => hfm (e i)) (fun i => hfp (e i)) (fun i => hfb (e i))
    have hh := htest _ (hunit e₀) _ (hunit e₁) _ (hunit e₂)
    dsimp only [e₀,e₁,e₂] at hh
    rw [← productTest_eq_blockTest f] at hh
    have he : (fun X => ∏ i, f i (X i)) = (π ⁻¹' (univ.pi S)).indicator (fun _ => 1) := by
      funext X
      by_cases h : π X ∈ univ.pi S
      · have hall (i : Fin m) : X i ∈ π₁ ⁻¹' S i := (mem_univ_pi.mp h) i
        rw [indicator_of_mem (show X ∈ π ⁻¹' univ.pi S from h)]
        simp only [f, indicator_of_mem (hall _), Finset.prod_const_one]
      · have hnot : ∃ i : Fin m, X i ∉ π₁ ⁻¹' S i := by
          by_contra hn
          push Not at hn
          exact h (mem_univ_pi.mpr hn)
        obtain ⟨i,hi⟩ := hnot
        rw [indicator_of_notMem (show X ∉ π ⁻¹' univ.pi S from h)]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)
    rw [he] at hh
    have hSπ := hπ (MeasurableSet.univ_pi hS)
    have hi (σ : PositionMeasures m) (hσ : IsProjectedMeasure l σ) :
        integrateSigned σ ((π ⁻¹' univ.pi S).indicator (fun _ => 1)) = σ (univ.pi S) := by
      let _ : IsFiniteMeasure σ.variation := SignedMeasure.totalVariation_eq_variation σ ▸ inferInstance
      unfold integrateSigned
      rw [VectorMeasure.integral_indicator_const 1 hSπ]
      change 1 * σ (π ⁻¹' univ.pi S) = _
      rw [one_mul, ← VectorMeasure.map_apply _ hπ (MeasurableSet.univ_pi hS), hσ]
    rwa [hi ν hν, hi ρ hρ] at hh
  refine VectorMeasure.ext_of_generateFrom C ?_ generateFrom_pi.symm isPiSystem_pi ?_
  · rintro _ ⟨S,hS,rfl⟩
    exact hbox S fun i => hS i (mem_univ i)
  · have hh : univ.pi (fun _ : Fin m => (univ : Set Plane)) = univ := by ext; simp
    simpa only [hh] using hbox (fun _ => univ) (fun _ => MeasurableSet.univ)

/-- Extend the formula for blocks of futures with a frozen start to all tests, by means of
the represented row. -/
public theorem outputAction_of_blockAction (η : Mollifier) {d : ℝ}
    (hd : 0 < d) (hd₁ : d ≤ 1) {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) (D₁ D₂ : ℕ → ℝ)
    (hD₁ : ∀ j, D₁ j ∈ Ioc (0 : ℝ) 1) (hD₂ : ∀ j, D₂ j ∈ Ioc (0 : ℝ) 1)
    {T : ℝ} (hT : 0 ≤ T) (n₀ n₁ n₂ r₁ r₂ a : ℕ)
    (b : ℕ → ℕ → ℕ → ℝ) (ν : PositionMeasures (n₀+n₁+n₂+2*a))
    (ρ : PositionMeasures (n₀+n₁+n₂)) (hρ : IsProjectedMeasure l ρ)
    (hblock : ∀ f₀ ∈ unitTests l n₀, ∀ f₁ ∈ unitTests l n₁, ∀ f₂ ∈ unitTests l n₂,
      integrateSigned ρ (blockTest f₀ f₁ f₂) =
      integrateSigned ν (futureCoefficientRow η d l D₁ D₂ T n₀ n₁ n₂ r₁ r₂ a b
        (blockTest f₀ f₁ f₂))) :
    ∀ f ∈ unitTests l (n₀+n₁+n₂), integrateSigned ρ f = integrateSigned ν
      (futureCoefficientRow η d l D₁ D₂ T n₀ n₁ n₂ r₁ r₂ a b f) := by
  obtain ⟨O,hO⟩ := futureCoefficientOperator η hd hd₁ hl hlt D₁ D₂ hD₁ hD₂ hT n₀ n₁ n₂ r₁ r₂ a b
  have he : ρ = O ν := projected_ext_blockTest hl hlt hρ (hO ν).1
    fun f₀ hf₀ f₁ hf₁ f₂ hf₂ =>
      (hblock f₀ hf₀ f₁ hf₁ f₂ hf₂).trans ((hO ν).2 _ (blockTest_unit hf₀ hf₁ hf₂)).symm
  rw [he]
  exact (hO ν).2

end KPZ.Expansion
