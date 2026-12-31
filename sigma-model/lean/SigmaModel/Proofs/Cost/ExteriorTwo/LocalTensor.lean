module

public import SigmaModel.Proofs.Cost.ExteriorTwo.TensorDual
public import SigmaModel.Proofs.Cost.ExteriorTwo.SeparatedLaw
public import SigmaModel.Proofs.Cost.ExteriorTwo.RotationFields
public import SigmaModel.Proofs.Cost.ExteriorTwo.BoxCore
import Mathlib.Tactic.FinCases

/-! Applying the tensor dual estimate in the enlarged cells (L4836–L4847 and L4860). -/

public section

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace SigmaModel.CostExteriorTwo

open FormCalc Bg

variable {n t w : ℕ}

noncomputable section

/-- The one-form corresponding to a supported rotation. -/
@[expose] def supportedField (E : Finset (Site t w)) (A : Matrix (Fin n) (Fin n) ℝ)
    (q : Config (Site t w) n) : Idx (Site t w) n 1 → ℝ :=
  oneArr fun x i => supportedRotation E A q (x, i)

/-- The two inclusions of the cells into their disjoint union are complementary. -/
theorem regionInclusion_compl (Q : Fin 2 → Finset (Site t w))
    (hd : Disjoint (Q 0) (Q 1)) :
    IsCompl (range (regionInclusion Q 0)) (range (regionInclusion Q 1)) := by
  have he (i : Fin 2) (x : ↥(Finset.univ.biUnion Q)) :
      x ∈ range (regionInclusion Q i) ↔ x.val ∈ Q i := by
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have h : range (regionInclusion Q 1) = (range (regionInclusion Q 0))ᶜ := by
    ext x
    simp only [he, Set.mem_compl_iff]
    constructor
    · intro hx hy
      exact Finset.disjoint_left.mp hd hy hx
    · intro hx
      obtain ⟨i, hi⟩ := Finset.mem_biUnion.mp x.property
      fin_cases i
      · exact False.elim (hx hi.2)
      · exact hi.2
  rw [h]
  exact isCompl_compl

private theorem extend_supported (Q : Fin 2 → Finset (Site t w)) (j : Fin 2)
    (E : Finset (Site t w)) (hE : E ⊆ Q j) (A : Matrix (Fin n) (Fin n) ℝ)
    (η : Config (Site t w) n) (q : Config (Finset.univ.biUnion Q) n) :
    extendOne (regionInclusion Q j) (boxArr (Q j) (supportedField E A) η
      (q ∘ regionInclusion Q j)) =
      fun xi => supportedRotation E A (glue (Finset.univ.biUnion Q) q η) (xi.1.val, xi.2) := by
  classical
  funext xi
  by_cases hx : xi.1.val ∈ Q j
  · let y : Q j := ⟨xi.1, hx⟩
    have hy : Prod.map (regionInclusion Q j) id (y, xi.2) = xi := by
      ext <;> rfl
    rw [← hy]
    unfold extendOne
    have hinj : Function.Injective (Prod.map (regionInclusion Q j) (id : Fin n → Fin n)) :=
      (regionInclusion_injective Q j).prodMap Function.injective_id
    rw [hinj.extend_apply]
    simp only [boxArr, supportedField, oneArr]
    by_cases he : (y : Site t w) ∈ E
    · simp only [supportedRotation, he, ite_true, Prod.map_fst, Prod.map_snd, id_eq, rotField,
        regionInclusion]
      rw [glue_of_mem _ _ y.property]
      have hq := glue_of_mem q η (regionInclusion Q j y).property
      change glue (Finset.univ.biUnion Q) q η y.val = q (regionInclusion Q j y) at hq
      rw [hq]
      rfl
    · simp [supportedRotation, he, regionInclusion]
  · have hnot : xi ∉ range (Prod.map (regionInclusion Q j) (id : Fin n → Fin n)) := by
      rintro ⟨z, hz⟩
      apply hx
      rw [← congrArg (fun x => x.1.val) hz]
      exact z.1.property
    rw [extendOne, Function.extend_apply' _ _ _ hnot]
    have he : xi.1.val ∉ E := fun h => hx (hE h)
    simp [supportedRotation, he]

/-- The product source on the union is exactly the wedge of the two extended one-forms. -/
theorem wedge_restriction (Q E : Fin 2 → Finset (Site t w)) (hE : ∀ j, E j ⊆ Q j)
    (A : Fin 2 → Matrix (Fin n) (Fin n) ℝ) (η : Config (Site t w) n) :
    boxArr (Finset.univ.biUnion Q) (fun q => wedgeArr
        (supportedRotation (E 0) (A 0) q) (supportedRotation (E 1) (A 1) q)) η =
      fun q => wedgeArr
        (extendOne (regionInclusion Q 0)
          (boxArr (Q 0) (supportedField (E 0) (A 0)) η (q ∘ regionInclusion Q 0)))
        (extendOne (regionInclusion Q 1)
          (boxArr (Q 1) (supportedField (E 1) (A 1)) η (q ∘ regionInclusion Q 1))) := by
  funext q
  rw [extend_supported Q 0 (E 0) (hE 0), extend_supported Q 1 (E 1) (hE 1)]
  rfl

/-- Conditional tensor bound in the separated union. -/
theorem conditional_tensor_bound (hTwo : TwoRotations.Stmt) (hn : 0 < n)
    (β : ℝ) (Q E : Fin 2 → Finset (Site t w)) (hE : ∀ j, E j ⊆ Q j)
    (hd : ∀ i j, i ≠ j → Disjoint (Q i) (Q j))
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ Q i, ∀ k : Fin 2, x + step t w k ∉ Q j)
    (A : Fin 2 → Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i, (A i).transpose = -A i)
    (η : Config (Site t w) n) (v L : ℝ) (hv : 0 < v) (hL : 1 ≤ L) (N : ℕ) :
    let X := Finset.univ.biUnion Q
    let ν := condLaw β X η
    let F := fun q => wedgeArr (supportedRotation (E 0) (A 0) q)
      (supportedRotation (E 1) (A 1) q)
    let φ (j : Fin 2) := boxCls β (Q j) (supportedField (E j) (A j)) η
    ∀ P : FormSp ℝ ν 2, hodgeEnergy (fun _ => v) P ≠ ⊤ →
      (∀ᵐ q ∂ν, ∀ I : Idx X n 2, ((I 0).1.val ∈ Q 0 ↔ (I 1).1.val ∈ Q 0) →
        (P : Config X n → Arr ℝ X n 2) q I = 0) →
      ENNReal.ofReal (‖⟪boxCls β X F η, P⟫_ℝ‖ ^ 2) ≤
        ENNReal.ofReal (tensorBudget (φ 0) (φ 1) v L N ^ 2) * hodgeEnergy (fun _ => v) P := by
  intro X ν F φ P hP hcross
  have hLaw (j : Fin 2) : ∃ c : ℝ, condLaw β (Q j) η = expLaw fun u =>
      boxPotential β (Q j) η u + c := by
    obtain ⟨c, hc⟩ := (LawInstances.proof n t w hn β).1 (Q j) η
    exact ⟨c, by simpa [boxPotential] using hc (fun _ => 0) continuous_const⟩
  choose c hc using hLaw
  let U (j : Fin 2) (u : Q j → Amb n) := boxPotential β (Q j) η u + c j
  have hU (j : Fin 2) : ContDiff ℝ (↑(⊤ : ℕ∞)) (U j) :=
    (boxPotential_smooth β (Q j) η).add contDiff_const
  let s₁ := regionInclusion Q 0
  let s₂ := regionInclusion Q 1
  have hlaw : ν = expLaw (fun u => U 0 (u ∘ s₁) + U 1 (u ∘ s₂)) := by
    simpa only [Fin.sum_univ_two, s₁, s₂] using separated_expLaw hn β Q hd hsep η U
      (fun j => (hU j).continuous) (fun j => (hc j).symm)
  let W (j : Fin 2) := boxArr (Q j) (supportedField (E j) (A j)) η
  have hW (j : Fin 2) : IsClass (cls (expLaw (U j)) (W j)) (W j) := by
    let H (μ : Measure (Config (Q j) n)) : Prop := IsClass (cls μ (W j)) (W j)
    change H (expLaw (U j))
    rw [← hc j]
    exact supportedRotation_class hn β (Q j) (E j) (A j) (hA j) η
  have ht := tensor_energy_bound hTwo s₁ s₂ (regionInclusion_injective Q 0)
    (regionInclusion_injective Q 1) (regionInclusion_compl Q (hd 0 1 (by decide)))
    (U 0) (U 1) (hU 0) (hU 1) (cls (expLaw (U 0)) (W 0)) (cls (expLaw (U 1)) (W 1))
    (W 0) (W 1) (hW 0) (hW 1) v L hv hL N
  let H (μ₁ : Measure (Config (Q 0) n)) (μ₂ : Measure (Config (Q 1) n))
      (μ : Measure (Config X n)) : Prop :=
    ∀ P : FormSp ℝ μ 2, hodgeEnergy (fun _ => v) P ≠ ⊤ →
      (∀ᵐ q ∂μ, ∀ I : Idx X n 2, ((I 0).1 ∈ range s₁ ↔ (I 1).1 ∈ range s₁) →
        (P : Config X n → Arr ℝ X n 2) q I = 0) →
      ENNReal.ofReal (‖⟪cls μ (boxArr X F η), P⟫_ℝ‖ ^ 2) ≤
        ENNReal.ofReal (tensorBudget (cls μ₁ (W 0)) (cls μ₂ (W 1)) v L N ^ 2) *
          hodgeEnergy (fun _ => v) P
  have hH : H (expLaw (U 0)) (expLaw (U 1))
      (expLaw fun u => U 0 (u ∘ s₁) + U 1 (u ∘ s₂)) := by
    dsimp only [H, F, X]
    rw [wedge_restriction Q E hE A η]
    exact ht
  rw [← hc 0, ← hc 1, ← hlaw] at hH
  have he (x : X) : x ∈ range s₁ ↔ x.val ∈ Q 0 := by
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  apply hH P hP
  filter_upwards [hcross] with q hq
  simpa only [he] using hq

end

end SigmaModel.CostExteriorTwo
