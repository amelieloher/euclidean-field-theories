module

public import SigmaModel.Proofs.Euclid.Parameters.FamilyJets
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

/-! Mixed derivatives of products of polynomially bounded jets, P2:L2610–2614. -/

public section

open Finset Set Filter

namespace SigmaModel.EuclidCumulants

open EuclidParameters

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {d : ℕ} {U : Set (κ → ℝ)}

local notation "Z" => EuclidCoords ι d
local notation "P" => (κ → ℝ)
local notation "I" => (κ ⊕ EuclidCoord ι d)

theorem mixed_append (F : P → Z → ℝ) (D C : List I) :
    euclidMixed F (D ++ C) = euclidMixed (euclidMixed F C) D := by
  induction D with
  | nil => rfl
  | cons a D ih =>
    cases a <;> simp only [List.cons_append, euclidMixed, ih]

theorem mixed_congr {F G : P → Z → ℝ} (hU : IsOpen U)
    (h : ∀ t ∈ U, ∀ z, F t z = G t z) (D : List I) :
    ∀ t ∈ U, ∀ z, euclidMixed F D t z = euclidMixed G D t z := by
  induction D with
  | nil => exact h
  | cons a D ih =>
    intro t ht z
    cases a with
    | inl k =>
      have he : (fun u => euclidMixed F D u z) =ᶠ[nhds t]
          (fun u => euclidMixed G D u z) :=
        Filter.mem_of_superset (hU.mem_nhds ht) (fun u hu => ih u hu z)
      simp only [euclidMixed, Bg.coordDeriv, he.fderiv_eq]
    | inr c =>
      rw [euclidMixed, euclidMixed]
      exact congrArg (fun f => Bg.coordDeriv c f z) (funext (ih t ht))

omit [DecidableEq ι] [DecidableEq κ] in
private theorem differentiable_param {F : P → Z → ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) (U ×ˢ Set.univ))
    {t : P} (ht : t ∈ U) (z : Z) :
    DifferentiableAt ℝ (fun u => F u z) t := by
  have h : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => F u z) t :=
    (hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ z⟩)).comp t
      (contDiff_id.prodMk contDiff_const).contDiffAt
  exact h.differentiableAt (by simp)

omit [DecidableEq ι] [DecidableEq κ] in
private theorem differentiable_space {F : P → Z → ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) (U ×ˢ Set.univ))
    {t : P} (ht : t ∈ U) (z : Z) :
    DifferentiableAt ℝ (F t) z := by
  have h : ContDiffAt ℝ (⊤ : ℕ∞) (F t) z :=
    (hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ z⟩)).comp z
      (contDiff_const.prodMk contDiff_id).contDiffAt
  exact h.differentiableAt (by simp)

private theorem mixed_sum {J : Type*} (s : Finset J) (F : J → P → Z → ℝ)
    (hU : IsOpen U)
    (hF : ∀ i ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (F i)) (U ×ˢ Set.univ))
    (D : List I) :
    ∀ t ∈ U, ∀ z, euclidMixed (fun u x => ∑ i ∈ s, F i u x) D t z =
      ∑ i ∈ s, euclidMixed (F i) D t z := by
  induction D with
  | nil => intros; rfl
  | cons a D ih =>
    intro t ht z
    cases a with
    | inl k =>
      have he : (fun u => euclidMixed (fun u x => ∑ i ∈ s, F i u x) D u z) =ᶠ[nhds t]
          (fun u => ∑ i ∈ s, euclidMixed (F i) D u z) :=
        Filter.mem_of_superset (hU.mem_nhds ht) (fun u hu => ih u hu z)
      simp only [euclidMixed, Bg.coordDeriv, he.fderiv_eq]
      rw [fderiv_fun_sum (fun i hi => differentiable_param hU
        (mixed_smooth hU (hF i hi) D) ht z), _root_.sum_apply]
    | inr c =>
      have he : euclidMixed (fun u x => ∑ i ∈ s, F i u x) D t =
          fun x => ∑ i ∈ s, euclidMixed (F i) D t x := funext (ih t ht)
      simp only [euclidMixed, Bg.coordDeriv, he]
      rw [fderiv_fun_sum (fun i hi => differentiable_space hU
        (mixed_smooth hU (hF i hi) D) ht z), _root_.sum_apply]

private theorem coord_prod {J K : Type*} [DecidableEq J] [Fintype K] [DecidableEq K]
    (s : Finset J) (F : J → (K → ℝ) → ℝ) {t : K → ℝ}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) t) (k : K) :
    Bg.coordDeriv k (fun u => ∏ i ∈ s, F i u) t =
      ∑ i ∈ s, ∏ j ∈ s, Function.update (fun j => F j t) i (Bg.coordDeriv k (F i) t) j := by
  have h := HasFDerivAt.finsetProd (fun i hi => (hF i hi).hasFDerivAt)
  simp only [Bg.coordDeriv, h.fderiv, _root_.sum_apply,
    smul_apply, smul_eq_mul]
  apply sum_congr rfl
  intro i hi
  rw [prod_update_of_mem hi, mul_comm, sdiff_singleton_eq_erase]

/-- One partial derivative of a product differentiates one labeled factor at a time. -/
theorem mixed_product_single {J : Type*} [DecidableEq J] (s : Finset J)
    (F : J → P → Z → ℝ) (hU : IsOpen U)
    (hF : ∀ i ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (F i)) (U ×ˢ Set.univ))
    (a : I) {t : P} (ht : t ∈ U) (z : Z) :
    euclidMixed (fun u x => ∏ i ∈ s, F i u x) [a] t z =
      ∑ i ∈ s, ∏ j ∈ s, Function.update F i (euclidMixed (F i) [a]) j t z := by
  cases a with
  | inl k =>
    simp only [euclidMixed]
    rw [coord_prod s (fun i u => F i u z) (fun i hi => differentiable_param hU
      (hF i hi) ht z) k]
    apply sum_congr rfl
    intro i _
    apply prod_congr rfl
    intro j _
    by_cases hj : j = i <;> simp [hj]
  | inr c =>
    simp only [euclidMixed]
    rw [coord_prod s (fun i x => F i t x) (fun i hi => differentiable_space hU
      (hF i hi) ht z) c]
    apply sum_congr rfl
    intro i _
    apply prod_congr rfl
    intro j _
    by_cases hj : j = i <;> simp [hj]

private theorem product_smooth {J : Type*} (s : Finset J)
    (F : P → Z → ℝ) (hU : IsOpen U)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) (U ×ˢ Set.univ))
    (D : J → List I) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (fun t z =>
      ∏ j ∈ s, euclidMixed F (D j) t z)) (U ×ˢ Set.univ) := by
  exact contDiffOn_prod (fun j _ => mixed_smooth hU hF (D j))

private theorem product_polynomial_bound {J : Type*} [DecidableEq J] (s : Finset J)
    (F : P → Z → ℝ) (hU : IsOpen U)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) (U ×ˢ Set.univ))
    {V : Set P} (hV : V ⊆ U)
    (hbound : ∀ D : List I, ∃ (A : ℝ) (k : ℕ), 0 ≤ A ∧
      ∀ t ∈ V, ∀ z, |euclidMixed F D t z| ≤ A * (1 + ‖z‖) ^ k)
    (D : List I) (C : J → List I) :
    ∃ (A : ℝ) (k : ℕ), 0 ≤ A ∧
      ∀ t ∈ V, ∀ z, |euclidMixed (fun u x => ∏ j ∈ s, euclidMixed F (C j) u x) D t z| ≤
        A * (1 + ‖z‖) ^ k := by
  induction D using List.reverseRecOn generalizing C with
  | nil =>
    choose A k hA hAk using fun j => hbound (C j)
    refine ⟨∏ j ∈ s, A j, ∑ j ∈ s, k j, prod_nonneg (fun j _ => hA j), ?_⟩
    intro t ht z
    simp only [euclidMixed, abs_prod, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => hAk j t ht z)
  | append_singleton D a ih =>
    let C' (j : J) := Function.update C j (a :: C j)
    let G (j : J) (t : P) (z : Z) := ∏ i ∈ s, euclidMixed F (C' j i) t z
    have he : ∀ t ∈ U, ∀ z,
        euclidMixed (fun u x => ∏ j ∈ s, euclidMixed F (C j) u x) [a] t z =
          ∑ j ∈ s, G j t z := by
      intro t ht z
      rw [mixed_product_single s _ hU (fun j _ => mixed_smooth hU hF (C j)) a ht z]
      apply sum_congr rfl
      intro j _
      apply prod_congr rfl
      intro i _
      by_cases hi : i = j
      · subst i
        simp only [C', Function.update_self]
        rw [show a :: C j = [a] ++ C j by rfl, mixed_append]
      · simp [C', Function.update_of_ne hi]
    choose A k hA hAk using fun j => ih (C' j)
    let K := ∑ j ∈ s, k j
    refine ⟨∑ j ∈ s, A j, K, sum_nonneg (fun j _ => hA j), ?_⟩
    intro t ht z
    rw [mixed_append, mixed_congr hU he D t (hV ht) z,
      mixed_sum s G hU (fun j _ => product_smooth s F hU hF (C' j)) D t (hV ht) z,
      sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j hj
    exact (hAk j t ht z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg z) : 1 ≤ 1 + ‖z‖)
        (single_le_sum (fun i _ => Nat.zero_le (k i)) hj)) (hA j))

/-- Products of arbitrarily chosen mixed jets of one parameter test are parameter tests. -/
theorem product_paramTest {J : Type*} [DecidableEq J] (s : Finset J)
    {F : P → Z → ℝ} (hF : EuclidParamTest U F) (C : J → List I) :
    EuclidParamTest U (fun u x => ∏ j ∈ s, euclidMixed F (C j) u x) := by
  refine ⟨hF.1, product_smooth s F hF.1 hF.2.1 C, ?_⟩
  intro t ht
  obtain ⟨r, hr, hrU, hbound⟩ := hF.2.2 t ht
  exact ⟨r, hr, hrU, fun D => product_polynomial_bound s F hF.1 hF.2.1
    hrU hbound D C⟩

end SigmaModel.EuclidCumulants

