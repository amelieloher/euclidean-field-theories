module

public import SigmaModel.Proofs.Screen.PairWedge.Fields
public import SigmaModel.Proofs.Screen.PairWedge.Localisation
public import SigmaModel.Proofs.Screen.PairWedge.Averaging
public import SigmaModel.Proofs.Bg.Laws.Kernel.Markov
import Mathlib.Tactic.FinCases

/-! The inverse estimate on a single separated union, L5924–L5965. -/

public section

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace SigmaModel.ScreenPairWedge

open FormCalc Bg CostExteriorTwo ScreenSeparatedDual

variable {n t w : ℕ}

noncomputable section

/-- Complex one-form of a supported coordinate rotation. -/
@[expose] def oneField (D : Finset (Site t w)) (A : Matrix (Fin n) (Fin n) ℝ)
    (q : Config (Site t w) n) (I : Idx (Site t w) n 1) : ℂ :=
  (supportedField D A q I : ℝ)

theorem one_class (β : ℝ) (Q D : Finset (Site t w))
    (η : Config (Site t w) n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    IsClass (boxCls β Q (oneField D A) η) (boxArr Q (oneField D A) η) := by
  have hf (q : Config Q n) :
      arr (boxArr Q (supportedField D A) η q) ∈ fibre ℝ q 1 := by
    constructor
    · intro I k l hkl
      exact False.elim (hkl (Subsingleton.elim _ _))
    · intro I k z
      have hk : k = 0 := Subsingleton.elim _ _
      subst k
      by_cases hz : z.val ∈ D
      · simp only [arr, boxArr, supportedField, oneArr, Function.update_self,
          supportedRotation, hz, ite_true, WithLp.ofLp_toLp, Nat.factorial_one,
          Nat.cast_one, Real.sqrt_one, inv_one, RCLike.ofReal_real_eq_id, id_eq, one_mul]
        have h := rotation_tangent A hA (glue Q q η) z.val
        rw [glue_of_mem q η z.property] at h
        exact h
      · simp [arr, boxArr, supportedField, oneArr, supportedRotation, hz]
  apply boxClass Q η (oneField D A)
  · intro I
    exact Complex.continuous_ofReal.comp (supportedRotation_continuous D A (I 0))
  · intro q
    exact fibre_ofReal q 1 _ (hf q)

theorem complex_one_cost (hComplex : FormComplexify.Stmt) (hn : 0 < n) (β s : ℝ)
    (Q D : Finset (Site t w)) (η : Config (Site t w) n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    let R := boxCls β Q (supportedField D A) η
    let C := boxCls β Q (oneField D A) η
    ‖C‖ ^ 2 = ‖R‖ ^ 2 ∧ minCost (fun _ => s / √β) C =
      ‖boxPair β s Q (supportedField D A) η‖ ^ 2 := by
  intro R C
  have := isProbabilityMeasure_condLaw hn β Q η
  have hr : IsClass R (boxArr Q (supportedField D A) η) :=
    supportedRotation_class hn β Q D A hA η
  have hc := one_class β Q D η A hA
  exact complex_class_cost hComplex 1 _ R C hr hc (fun _ => s / √β)

private theorem extendOne_cast {ι κ : Type} (s : κ → ι) (hs : Function.Injective s)
    (W : Idx κ n 1 → ℝ) (z : ι × Fin n) :
    extendOne s (fun I => (W I : ℂ)) z = (extendOne s W z : ℝ) := by
  classical
  let f := Prod.map s (id : Fin n → Fin n)
  have hf : Function.Injective f := hs.prodMap Function.injective_id
  by_cases hz : z ∈ range f
  · obtain ⟨x, rfl⟩ := hz
    unfold extendOne
    rw [hf.extend_apply, hf.extend_apply]
  · unfold extendOne
    rw [Function.extend_apply' _ _ _ hz, Function.extend_apply' _ _ _ hz]
    simp

theorem wedge_restriction_complex (Q E : Fin 2 → Finset (Site t w)) (hE : ∀ j, E j ⊆ Q j)
    (A : Fin 2 → Matrix (Fin n) (Fin n) ℝ) (η : Config (Site t w) n) :
    boxArr (Finset.univ.biUnion Q) (wedgeField (E 0) (E 1) (A 0) (A 1)) η =
      fun q => wedgeArr
        (extendOne (regionInclusion Q 0)
          (boxArr (Q 0) (oneField (E 0) (A 0)) η (q ∘ regionInclusion Q 0)))
        (extendOne (regionInclusion Q 1)
          (boxArr (Q 1) (oneField (E 1) (A 1)) η (q ∘ regionInclusion Q 1))) := by
  funext q I
  have he := congrFun (congrFun (wedge_restriction Q E hE A η) q) I
  simp only [boxArr] at he
  simp only [boxArr, wedgeField]
  rw [he]
  unfold wedgeArr wedgeCoeffs
  have hc (j : Fin 2) :
      boxArr (Q j) (oneField (E j) (A j)) η (q ∘ regionInclusion Q j) =
        fun I => ((boxArr (Q j) (supportedField (E j) (A j)) η
          (q ∘ regionInclusion Q j) I : ℝ) : ℂ) := rfl
  rw [hc 0, hc 1]
  rw [extendOne_cast _ (regionInclusion_injective Q 0),
    extendOne_cast _ (regionInclusion_injective Q 1),
    extendOne_cast _ (regionInclusion_injective Q 0),
    extendOne_cast _ (regionInclusion_injective Q 1)]
  push_cast
  rfl

/-- Tensor duality against a graph test with one label in each region. -/
theorem tensor_graph (hTwo : TwoRotations.Stmt) (hn : 0 < n)
    (β : ℝ) (Q E : Fin 2 → Finset (Site t w)) (hE : ∀ j, E j ⊆ Q j)
    (hd : ∀ i j, i ≠ j → Disjoint (Q i) (Q j))
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ Q i, ∀ k : Fin 2, x + step t w k ∉ Q j)
    (A : Fin 2 → Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i, (A i).transpose = -A i)
    (η : Config (Site t w) n) (v L : ℝ) (hv : 0 < v) (hL : 1 ≤ L) (N : ℕ) :
    let X := Finset.univ.biUnion Q
    let ν := condLaw β X η
    let F := wedgeField (E 0) (E 1) (A 0) (A 1)
    let φ (j : Fin 2) := boxCls β (Q j) (oneField (E j) (A j)) η
    ∀ P ∈ hodgeGraph ℂ ν (fun _ => v) 1,
      (∀ᵐ q ∂ν, ∀ I : Idx X n 2, ((I 0).1.val ∈ Q 0 ↔ (I 1).1.val ∈ Q 0) →
        (P.fst : Config X n → Arr ℂ X n 2) q I = 0) →
      ‖⟪boxCls β X F η, P.fst⟫_ℂ‖ ≤ tensorBudget (φ 0) (φ 1) v L N * ‖P‖ := by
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
  let W (j : Fin 2) := boxArr (Q j) (oneField (E j) (A j)) η
  have hW (j : Fin 2) : IsClass (cls (expLaw (U j)) (W j)) (W j) := by
    let H (μ : Measure (Config (Q j) n)) : Prop := IsClass (cls μ (W j)) (W j)
    change H (expLaw (U j))
    rw [← hc j]
    exact one_class β (Q j) (E j) η (A j) (hA j)
  let H (μ₁ : Measure (Config (Q 0) n)) (μ₂ : Measure (Config (Q 1) n))
      (μ : Measure (Config X n)) : Prop :=
    ∀ P ∈ hodgeGraph ℂ μ (fun _ => v) 1,
      (∀ᵐ q ∂μ, ∀ I : Idx X n 2, ((I 0).1 ∈ range s₁ ↔ (I 1).1 ∈ range s₁) →
        (P.fst : Config X n → Arr ℂ X n 2) q I = 0) →
      ‖⟪cls μ (boxArr X F η), P.fst⟫_ℂ‖ ≤
        tensorBudget (cls μ₁ (W 0)) (cls μ₂ (W 1)) v L N * ‖P‖
  have hH : H (expLaw (U 0)) (expLaw (U 1))
      (expLaw fun u => U 0 (u ∘ s₁) + U 1 (u ∘ s₂)) := by
    dsimp only [H, F, X]
    rw [wedge_restriction_complex Q E hE A η]
    intro P' hP' hpc
    exact (hTwo ℂ X (Q 0) (Q 1) n s₁ s₂ (regionInclusion_injective Q 0)
      (regionInclusion_injective Q 1) (regionInclusion_compl Q (hd 0 1 (by decide)))
      (U 0) (U 1) (hU 0) (hU 1) (cls (expLaw (U 0)) (W 0))
      (cls (expLaw (U 1)) (W 1)) (W 0) (W 1) (hW 0) (hW 1) v hv P' hP' hpc L N hL).2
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

/-- A one-member localization in the separated union keeps just the mixed labels. -/
theorem tensor_inverse (hcut : CutoffFamily.Stmt) (hdual : HodgeNormDual.Stmt)
    (hTwo : TwoRotations.Stmt) (hn : 2 ≤ n) {β h L M D : ℝ} (hβ : 0 < β)
    (hh : 0 < h) (hL : 1 ≤ L) (hM : 0 ≤ M)
    (Q E : Fin 2 → Finset (Site t w)) (hE : ∀ j, E j ⊆ Q j)
    (hd : ∀ i j, i ≠ j → Disjoint (Q i) (Q j))
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ Q i, ∀ k : Fin 2, x + step t w k ∉ Q j)
    (A : Fin 2 → Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i, (A i).transpose = -A i)
    (η : Config (Site t w) n) (N : ℕ)
    (χ : (Fin 2 → Site t w) → ℝ)
    (hχ : ∀ (σ : Equiv.Perm (Fin 2)) l, χ (l ∘ σ) = χ l)
    (hsq : ∀ l, χ l ^ 2 ≤ M)
    (hdiff : ∀ x y, siteDist x y = 1 → ∀ l : Fin 1 → Site t w,
      (χ (Fin.cons x l) - χ (Fin.cons y l)) ^ 2 ≤ D ^ 2)
    (hcross : ∀ l, (∀ k, l k ∈ Finset.univ.biUnion Q) →
      (l 0 ∈ Q 0 ↔ l 1 ∈ Q 0) → χ l = 0)
    (hone : ∀ q I, wedgeField (E 0) (E 1) (A 0) (A 1) q I ≠ 0 → χ (labels I) = 1) :
    let X := Finset.univ.biUnion Q
    let F := wedgeField (E 0) (E 1) (A 0) (A 1)
    let φ (j : Fin 2) := boxCls β (Q j) (oneField (E j) (A j)) η
    screenBoxInverse β h X F η ≤
      (2 * M + 8 * h ^ 2 * D ^ 2) * tensorBudget (φ 0) (φ 1) (h / √β) L N ^ 2 := by
  intro X F φ
  let C := 2 * M + 8 * h ^ 2 * D ^ 2
  let B := tensorBudget (φ 0) (φ 1) (h / √β) L N
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hB : 0 ≤ B := tensorBudget_nonneg _ _ _ _ hL _
  change screenInverseSq (fun _ => h / √β) (boxCls β X F η) ≤ C * B ^ 2
  refine (inverse_le hdual _ _ (C := √C * B) ?_).trans_eq ?_
  · intro P hP
    obtain ⟨Z, hZ, hZN⟩ := conditional_cutoffs (p := 1) hcut hn hβ hh hM X η
      (F := Unit) (fun _ => χ) (fun _ => hχ) (fun l => by simpa using hsq l)
      (fun x y hxy l => by simpa using hdiff x y hxy l) P hP
    let z := Z ()
    have hz := hZ ()
    have hnorm : ‖z‖ ≤ √C * ‖P‖ := by
      have h := Real.sqrt_le_sqrt hZN
      simp only [Fintype.sum_unique, Nat.reduceAdd, Nat.cast_ofNat] at h
      norm_num at h
      exact h
    have hclass := boxClass (β := β) X η F
      (wedge_continuous (E 0) (E 1) (A 0) (A 1))
      (wedge_fibre_complex (E 0) (E 1) (A 0) (A 1) (hA 0) (hA 1) X η)
    rw [pairing_cutoff_eq X η F hclass χ hone P.fst z.fst hz.2]
    have hzc : ∀ᵐ q ∂condLaw β X η, ∀ I : Idx X n 2,
        ((I 0).1.val ∈ Q 0 ↔ (I 1).1.val ∈ Q 0) →
        (z.fst : Config X n → Arr ℂ X n 2) q I = 0 := by
      filter_upwards [hz.2] with q hq I hc
      have h := hcross (Subtype.val ∘ labels I) (fun k => (I k).1.property) hc
      rw [hq I, h]
      simp
    calc
      _ ≤ B * ‖z‖ := tensor_graph hTwo (by omega) β Q E hE hd hsep A hA η
        (h / √β) L (by positivity) hL N z hz.1 hzc
      _ ≤ B * (√C * ‖P‖) := mul_le_mul_of_nonneg_left hnorm hB
      _ = _ := by ring
  · rw [mul_pow, Real.sq_sqrt hC]

end

end SigmaModel.ScreenPairWedge


