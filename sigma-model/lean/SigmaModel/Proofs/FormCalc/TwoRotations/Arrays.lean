module

public import SigmaModel.Defs.FormCalc.Products
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi

/-!
# Inserting tensors of components in disjoint sets of labels
For TwoRotations and RotationScore (L4836, L5928).
-/

public section

namespace SigmaModel.FormCalc.TwoRotations

variable {ι κ : Type} [Fintype ι] [Fintype κ] {𝕜 : Type} [RCLike 𝕜] {n p : ℕ}

/-- The injection of ordered slots induced by an injection of sites. -/
@[expose] def slotMap (s : κ → ι) (I : Idx κ n p) : Idx ι n p :=
  fun k => (s (I k).1, (I k).2)

omit [Fintype ι] [Fintype κ] in
theorem slotMap_injective {s : κ → ι} (hs : Function.Injective s) :
    Function.Injective (slotMap (n := n) (p := p) s) := by
  intro I J h
  funext k
  have hk : (s (I k).1, (I k).2) = (s (J k).1, (J k).2) := congrFun h k
  exact Prod.ext (hs (congrArg Prod.fst hk)) (congrArg (fun a : ι × Fin n => a.2) hk)

/-- Extension by zero in every slot. -/
@[expose] noncomputable def extendSlots (s : κ → ι) (A : Idx κ n p → 𝕜) : Idx ι n p → 𝕜 :=
  Function.extend (slotMap s) A 0

omit [Fintype ι] [Fintype κ] in
theorem extendSlots_apply {s : κ → ι} (hs : Function.Injective s)
    (A : Idx κ n p → 𝕜) (I : Idx κ n p) :
    extendSlots s A (slotMap s I) = A I :=
  (slotMap_injective hs).extend_apply A 0 I

omit [Fintype ι] [Fintype κ] in
theorem extendSlots_zero {s : κ → ι} (A : Idx κ n p → 𝕜)
    {I : Idx ι n p} (h : ∃ k, (I k).1 ∉ Set.range s) :
    extendSlots s A I = 0 := by
  obtain ⟨k, hk⟩ := h
  apply Function.extend_apply'
  rintro ⟨J, hJ⟩
  exact hk ⟨(J k).1, congrArg Prod.fst (congrFun hJ k)⟩

theorem extendSlots_sum_sq {s : κ → ι} (hs : Function.Injective s) (A : Idx κ n p → 𝕜) :
    ∑ I, ‖extendSlots s A I‖ ^ 2 = ∑ I, ‖A I‖ ^ 2 := by
  classical
  let f : Idx κ n p ↪ Idx ι n p := ⟨slotMap s, slotMap_injective hs⟩
  calc
    _ = ∑ I ∈ Finset.univ.map f, ‖extendSlots s A I‖ ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro I _ hI
      have hr : I ∉ Set.range (slotMap s) := by
        rintro ⟨J, rfl⟩
        exact hI (Finset.mem_map.mpr ⟨J, Finset.mem_univ _, rfl⟩)
      rw [extendSlots, Function.extend_apply' _ _ _ hr]
      simp
    _ = _ := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun I _ => by rw [show f I = slotMap s I from rfl,
        extendSlots_apply hs]

section One
variable {κ' : Type} [Fintype κ'] {s : κ → ι} {t : κ' → ι}

/-- A one-form on the second factor wedged on the left of a form on the first factor. -/
@[expose] noncomputable def insertOne (s : κ → ι) (t : κ' → ι)
    (A : Idx κ n p → 𝕜) (B : Idx κ' n 1 → 𝕜) : Idx ι n (p + 1) → 𝕜 :=
  fun I => ∑ k : Fin (p + 1), (-1 : 𝕜) ^ (k : ℕ) *
    extendSlots t B (fun _ => I k) * extendSlots s A (I ∘ k.succAbove)

omit [Fintype ι] [Fintype κ] [Fintype κ'] in
private theorem term_zero_of_other (hd : Disjoint (Set.range s) (Set.range t))
    (A : Idx κ n p → 𝕜) (B : Idx κ' n 1 → 𝕜) (I : Idx ι n (p + 1))
    (k l : Fin (p + 1)) (hkl : k ≠ l)
    (hk : (-1 : 𝕜) ^ (k : ℕ) * extendSlots t B (fun _ => I k) *
      extendSlots s A (I ∘ k.succAbove) ≠ 0) :
    (-1 : 𝕜) ^ (l : ℕ) * extendSlots t B (fun _ => I l) *
      extendSlots s A (I ∘ l.succAbove) = 0 := by
  have hkt : (I k).1 ∈ Set.range t := by
    by_contra hn
    exact hk (by rw [extendSlots_zero B ⟨0, hn⟩]; simp)
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hkl
  have hz : extendSlots s A (I ∘ l.succAbove) = 0 := by
    apply extendSlots_zero
    refine ⟨j, ?_⟩
    change (I (l.succAbove j)).1 ∉ Set.range s
    rw [hj]
    exact fun h => Set.disjoint_left.mp hd h hkt
  rw [hz, mul_zero]

private theorem sq_sum_one {J : Type} [Fintype J] (f : J → 𝕜)
    (h : ∀ i j, i ≠ j → f i ≠ 0 → f j = 0) :
    ‖∑ i, f i‖ ^ 2 = ∑ i, ‖f i‖ ^ 2 := by
  classical
  by_cases h0 : ∃ i, f i ≠ 0
  · obtain ⟨i, hi⟩ := h0
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · intro j _ hj
      rw [h i j hj.symm hi]
      simp
    · simp
    · intro j _ hj
      exact h i j hj.symm hi
    · simp
  · push Not at h0
    simp [h0]

private theorem sum_term_sq (A : Idx ι n p → 𝕜) (B : Idx ι n 1 → 𝕜)
    (k : Fin (p + 1)) :
    ∑ I : Idx ι n (p + 1), ‖B (fun _ => I k) * A (I ∘ k.succAbove)‖ ^ 2 =
      (∑ J, ‖B J‖ ^ 2) * ∑ I, ‖A I‖ ^ 2 := by
  let e := Fin.insertNthEquiv (fun _ : Fin (p + 1) => ι × Fin n) k
  rw [← Equiv.sum_comp e]
  simp only [e, Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same,
    Function.comp_def, Fin.insertNth_apply_succAbove, norm_mul, mul_pow]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  congr 1
  exact Equiv.sum_comp (Equiv.funUnique (Fin 1) (ι × Fin n)).symm
    (fun J => ‖B J‖ ^ 2)

/-- Isometry of wedge coefficients on disjoint sites, before dividing by the factorials. -/
theorem insertOne_sum_sq (hs : Function.Injective s) (ht : Function.Injective t)
    (hd : Disjoint (Set.range s) (Set.range t))
    (A : Idx κ n p → 𝕜) (B : Idx κ' n 1 → 𝕜) :
    ∑ I, ‖insertOne s t A B I‖ ^ 2 =
      (p + 1 : ℝ) * ((∑ I, ‖A I‖ ^ 2) * ∑ J, ‖B J‖ ^ 2) := by
  unfold insertOne
  simp_rw [sq_sum_one _ (term_zero_of_other hd A B _), norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul]
  rw [Finset.sum_comm]
  have h (k : Fin (p + 1)) :
      (∑ I : Idx ι n (p + 1),
        (‖extendSlots t B (fun _ => I k)‖ * ‖extendSlots s A (I ∘ k.succAbove)‖) ^ 2) =
      (∑ J, ‖B J‖ ^ 2) * ∑ I, ‖A I‖ ^ 2 := by
    simp_rw [← norm_mul]
    rw [sum_term_sq, extendSlots_sum_sq hs A, extendSlots_sum_sq ht B]
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  ring

private theorem arr_norm_sq (A : Idx κ n p → 𝕜) :
    ‖arr A‖ ^ 2 = (p.factorial : ℝ)⁻¹ * ∑ I, ‖A I‖ ^ 2 := by
  have h : 0 < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [arr, WithLp.ofLp_toLp, norm_mul, RCLike.norm_ofReal, abs_inv,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt h.le,
    ← Finset.mul_sum]

/-- The factorial normalization makes separate wedges isometric. -/
theorem insertOne_norm (hs : Function.Injective s) (ht : Function.Injective t)
    (hd : Disjoint (Set.range s) (Set.range t))
    (A : Idx κ n p → 𝕜) (B : Idx κ' n 1 → 𝕜) :
    ‖arr (insertOne s t A B)‖ = ‖arr A‖ * ‖arr B‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, arr_norm_sq, arr_norm_sq, arr_norm_sq, insertOne_sum_sq hs ht hd]
  simp only [Nat.cast_one, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add]
  have hp : (p.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
  field_simp
  ring

/-- Multiplication by a scalar on a disjoint region is isometric on elementary tensors. -/
theorem extendSlots_mul_norm {s : κ → ι} (hs : Function.Injective s)
    (A : Idx κ n p → 𝕜) (b : 𝕜) :
    ‖arr (fun I => b * extendSlots s A I)‖ = ‖arr A‖ * ‖b‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, arr_norm_sq, arr_norm_sq]
  simp only [norm_mul, mul_pow, ← Finset.mul_sum, extendSlots_sum_sq hs]
  ring

end One

/-- Cancelling the component normalization. -/
theorem arr_component_eq (A : Arr 𝕜 κ n p) : arr (component A) = A := by
  have h : Real.sqrt (p.factorial : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.factorial_pos p))).ne'
  apply PiLp.ext
  intro I
  simp only [arr, component, WithLp.ofLp_toLp, ← mul_assoc, ← RCLike.ofReal_mul,
    inv_mul_cancel₀ h, RCLike.ofReal_one, one_mul]

theorem component_arr_eq (A : Idx κ n p → 𝕜) : component (arr A) = A := by
  have h : Real.sqrt (p.factorial : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.factorial_pos p))).ne'
  funext I
  simp only [arr, component, WithLp.ofLp_toLp, ← mul_assoc, ← RCLike.ofReal_mul,
    mul_inv_cancel₀ h, RCLike.ofReal_one, one_mul]

omit [Fintype ι] [Fintype κ] in
theorem extendSlots_add {s : κ → ι} (hs : Function.Injective s)
    (A B : Idx κ n p → 𝕜) (I : Idx ι n p) :
    extendSlots s (A + B) I = extendSlots s A I + extendSlots s B I := by
  by_cases h : I ∈ Set.range (slotMap s)
  · obtain ⟨J, rfl⟩ := h
    simp [extendSlots_apply hs, Pi.add_apply]
  · simp [extendSlots, Function.extend_apply' _ _ _ h]

omit [Fintype ι] [Fintype κ] in
theorem extendSlots_smul {s : κ → ι} (hs : Function.Injective s)
    (c : 𝕜) (A : Idx κ n p → 𝕜) (I : Idx ι n p) :
    extendSlots s (c • A) I = c * extendSlots s A I := by
  by_cases h : I ∈ Set.range (slotMap s)
  · obtain ⟨J, rfl⟩ := h
    simp [extendSlots_apply hs, Pi.smul_apply, smul_eq_mul]
  · simp [extendSlots, Function.extend_apply' _ _ _ h]

theorem component_add (A B : Arr 𝕜 κ n p) :
    component (A + B) = component A + component B := by
  funext I
  simp [component, PiLp.add_apply, mul_add]

theorem component_smul (c : 𝕜) (A : Arr 𝕜 κ n p) :
    component (c • A) = c • component A := by
  funext I
  simp [component, PiLp.smul_apply, mul_left_comm]

section Bilinear

variable {κ' : Type} [Fintype κ'] {s : κ → ι} {t : κ' → ι}

noncomputable def insertOneLM (hs : Function.Injective s) (ht : Function.Injective t) :
    Arr 𝕜 κ n p →ₗ[𝕜] Arr 𝕜 κ' n 1 →ₗ[𝕜] Arr 𝕜 ι n (p + 1) where
  toFun A := {
    toFun B := arr (insertOne s t (component A) (component B))
    map_add' B C := by
      apply PiLp.ext
      intro I
      simp [arr, insertOne, component_add, extendSlots_add ht, add_mul, mul_add,
        Finset.sum_add_distrib]
    map_smul' c B := by
      apply PiLp.ext
      intro I
      simp only [arr, insertOne, component_smul, extendSlots_smul ht,
        PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, WithLp.ofLp_toLp]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring }
  map_add' A C := by
    ext B I
    simp [arr, insertOne, component_add, extendSlots_add hs, mul_add,
      Finset.sum_add_distrib]
  map_smul' c A := by
    apply LinearMap.ext
    intro B
    apply PiLp.ext
    intro I
    change (arr (insertOne s t (component (c • A)) (component B))) I =
      (c • arr (insertOne s t (component A) (component B))) I
    simp only [arr, insertOne, component_smul, extendSlots_smul hs,
      PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring

/-- The normalized elementary wedge as a bounded bilinear map. -/
noncomputable def insertOneCLM (hs : Function.Injective s) (ht : Function.Injective t)
    (hd : Disjoint (Set.range s) (Set.range t)) :
    Arr 𝕜 κ n p →L[𝕜] Arr 𝕜 κ' n 1 →L[𝕜] Arr 𝕜 ι n (p + 1) :=
  (insertOneLM hs ht).mkContinuous₂ 1 fun A B => by
    change ‖arr (insertOne s t (component A) (component B))‖ ≤ 1 * ‖A‖ * ‖B‖
    rw [insertOne_norm hs ht hd, arr_component_eq, arr_component_eq, one_mul]

theorem insertOneCLM_apply (hs : Function.Injective s) (ht : Function.Injective t)
    (hd : Disjoint (Set.range s) (Set.range t)) (A : Arr 𝕜 κ n p) (B : Arr 𝕜 κ' n 1) :
    insertOneCLM hs ht hd A B = arr (insertOne s t (component A) (component B)) := by
  rw [insertOneCLM, LinearMap.mkContinuous₂_apply]
  rfl

theorem insertOneCLM_norm (hs : Function.Injective s) (ht : Function.Injective t)
    (hd : Disjoint (Set.range s) (Set.range t)) (A : Arr 𝕜 κ n p) (B : Arr 𝕜 κ' n 1) :
    ‖insertOneCLM hs ht hd A B‖ = ‖A‖ * ‖B‖ := by
  rw [insertOneCLM_apply, insertOne_norm hs ht hd, arr_component_eq, arr_component_eq]

/-- The normalized product with a zero-form. -/
noncomputable def scalarProductLM (hs : Function.Injective s) :
    Arr 𝕜 κ n p →ₗ[𝕜] Arr 𝕜 κ' n 0 →ₗ[𝕜] Arr 𝕜 ι n p where
  toFun A := {
    toFun B := arr (fun I => component B default * extendSlots s (component A) I)
    map_add' B C := by
      apply PiLp.ext
      intro I
      simp [arr, component_add, Pi.add_apply, add_mul, mul_add]
    map_smul' c B := by
      apply PiLp.ext
      intro I
      simp only [arr, component_smul, Pi.smul_apply, smul_eq_mul, PiLp.smul_apply,
        WithLp.ofLp_toLp, RingHom.id_apply]
      ring }
  map_add' A C := by
    ext B I
    simp [arr, component_add, extendSlots_add hs, mul_add]
  map_smul' c A := by
    apply LinearMap.ext
    intro B
    apply PiLp.ext
    intro I
    change (arr (fun J => component B default * extendSlots s (component (c • A)) J)) I =
      (c • arr (fun J => component B default * extendSlots s (component A) J)) I
    simp only [arr, component_smul, extendSlots_smul hs, PiLp.smul_apply, smul_eq_mul,
      WithLp.ofLp_toLp]
    ring

private theorem zeroForm_norm (B : Arr 𝕜 κ' n 0) : ‖component B default‖ = ‖B‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  simp [component]

/-- Isometric elementary multiplication by a zero-form. -/
noncomputable def scalarProductCLM (hs : Function.Injective s) :
    Arr 𝕜 κ n p →L[𝕜] Arr 𝕜 κ' n 0 →L[𝕜] Arr 𝕜 ι n p :=
  (scalarProductLM hs).mkContinuous₂ 1 fun A B => by
    change ‖arr (fun I => component B default * extendSlots s (component A) I)‖ ≤ 1 * ‖A‖ * ‖B‖
    rw [extendSlots_mul_norm hs, arr_component_eq, zeroForm_norm, one_mul]

theorem scalarProductCLM_apply (hs : Function.Injective s) (A : Arr 𝕜 κ n p)
    (B : Arr 𝕜 κ' n 0) :
    scalarProductCLM hs A B =
      arr (fun I => component B default * extendSlots s (component A) I) := by
  rw [scalarProductCLM, LinearMap.mkContinuous₂_apply]
  rfl

theorem scalarProductCLM_norm (hs : Function.Injective s) (A : Arr 𝕜 κ n p)
    (B : Arr 𝕜 κ' n 0) :
    ‖scalarProductCLM hs A B‖ = ‖A‖ * ‖B‖ := by
  rw [scalarProductCLM_apply, extendSlots_mul_norm hs, arr_component_eq, zeroForm_norm]

end Bilinear

end SigmaModel.FormCalc.TwoRotations

