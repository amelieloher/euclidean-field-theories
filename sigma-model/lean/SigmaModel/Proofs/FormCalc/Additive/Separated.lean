module

public import SigmaModel.Proofs.FormCalc.Additive.Independent
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower
public import SigmaModel.Proofs.Bg.Laws.Tower.Fubini
public import SigmaModel.Proofs.Bg.Laws.Kernel.Locality

/-!
# Separated Gibbs regions and their conditional laws (L5633–L5645)
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Bg
open scoped InnerProductSpace ComplexConjugate

namespace SigmaModel.FormCalc.Additive

variable {I : Type} [Fintype I] {n t w : ℕ}

/-- Geometry and the input functions for the response comparison. -/
structure Regions (I : Type) [Fintype I] (n t w : ℕ) where
  Q : I → Finset (Site t w)
  disjoint : ∀ i j, i ≠ j → Disjoint (Q i) (Q j)
  separated : ∀ i j, i ≠ j → ∀ x ∈ Q i, ∀ k : Fin 2, x + step t w k ∉ Q j
  X : LocalFun (Site t w) n
  Y : I → LocalFun (Site t w) n
  agree : ∀ i, ∀ q q' : Config (Site t w) n, (∀ x ∉ Q i, q x = q' x) →
    X.val q - (Y i).val q = X.val q' - (Y i).val q'
  locality : ∀ i, ∀ q q' : Config (Site t w) n,
    (∀ x, (∀ j, j ≠ i → x ∉ Q j) → q x = q' x) → (Y i).val q = (Y i).val q'

variable (D : Regions I n t w)

noncomputable def Regions.union : Finset (Site t w) := Finset.univ.biUnion D.Q

theorem Regions.subset_union (i : I) : D.Q i ⊆ D.union := by
  classical
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩

/-- The law of a regional resampling only sees the spins off the union. -/
theorem Regions.law_eq (β : ℝ) (i : I) {q η : Config (Site t w) n}
    (h : ∀ x ∉ D.union, q x = η x) :
    condLaw β (D.Q i) q = condLaw β (D.Q i) η := by
  apply CondLawLocality.proof n t w β (D.Q i)
  intro x hx
  apply h x
  intro hU
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hU
  rcases hx with ⟨hxi, y, hy, k, hk⟩
  have hij : i ≠ j := fun he => hxi (he ▸ hj)
  rcases hk with hk | hk
  · exact D.separated i j hij y hy k (hk ▸ hj)
  · exact D.separated j i hij.symm x hj k (hk ▸ hy)

/-- The input on a region is unaffected by other regional spins. -/
theorem Regions.input_eq (i : I) {q η : Config (Site t w) n}
    (h : ∀ x ∉ D.union, q x = η x) (r : Config (D.Q i) n) :
    (D.Y i).val (glue (D.Q i) r q) = (D.Y i).val (glue (D.Q i) r η) := by
  apply D.locality i
  intro x hx
  by_cases hi : x ∈ D.Q i
  · simp [glue, hi]
  · rw [glue_of_notMem _ _ hi, glue_of_notMem _ _ hi]
    apply h x
    intro hU
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hU
    by_cases hij : j = i
    · exact hi (hij ▸ hj)
    · exact hx j hij hj

/-- On a regional fibre the global input and the regional input differ by a constant. -/
theorem Regions.input_add_const (i : I) {q η : Config (Site t w) n}
    (h : ∀ x ∉ D.union, q x = η x) (r : Config (D.Q i) n) :
    D.X.val (glue (D.Q i) r q) =
      (D.Y i).val (glue (D.Q i) r η) + (D.X.val q - (D.Y i).val q) := by
  have he := D.agree i (glue (D.Q i) r q) q (fun x hx => glue_of_notMem _ _ hx)
  rw [D.input_eq i h r] at he
  exact sub_eq_iff_eq_add'.mp he

/-- Resampling the union leaves its exterior spins fixed almost everywhere. -/
theorem Regions.ae_exterior (β : ℝ) (η : Config (Site t w) n) :
    ∀ᵐ q ∂condUpdate β D.union η, ∀ x ∉ D.union, q x = η x := by
  unfold condUpdate
  apply (ae_map_iff (continuous_glue D.union η).measurable.aemeasurable
    (show MeasurableSet {q : Config (Site t w) n | ∀ x ∉ D.union, q x = η x} from by
      rw [show {q : Config (Site t w) n | ∀ x ∉ D.union, q x = η x} =
        ⋂ (x : Site t w), ⋂ (_ : x ∉ D.union), {q : Config (Site t w) n | q x = η x} by
          ext q; simp]
      exact (isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply x) continuous_const).measurableSet)).2
  exact Filter.Eventually.of_forall fun r x hx => glue_of_notMem _ _ hx

/-- The regional restriction map is measure preserving into the conditional product law. -/
theorem Regions.product_preserving (hn : 0 < n) (β : ℝ) (η : Config (Site t w) n) :
    MeasurePreserving (fun q i => (D.Q i).restrict q) (condUpdate β D.union η)
      (Measure.pi fun i => condLaw β (D.Q i) η) := by
  refine ⟨Measurable.of_eval fun i => Finset.measurable_restrict _, ?_⟩
  exact CondSeparated.proof I n t w hn β D.Q D.disjoint D.separated η

end SigmaModel.FormCalc.Additive
