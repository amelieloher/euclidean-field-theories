module

public import SigmaModel.Statements.FormCalc.Subdivision

/-! Disjoint component restrictions and smooth dual densities (L4753–L4756). -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.FormCalc.Subdivision

variable {𝕜 : Type} [RCLike 𝕜] {n t w : ℕ} {Q E : Finset (Site t w)}

@[expose] def incl (h : E ⊆ Q) (x : E) : Q := ⟨x.val, h x.property⟩

@[expose] def idxIncl {p : ℕ} (h : E ⊆ Q) (J : Idx E n p) : Idx Q n p :=
  fun k => (incl h (J k).1, (J k).2)

theorem idxIncl_injective {p : ℕ} (h : E ⊆ Q) :
    Function.Injective (idxIncl (n := n) (p := p) h) := by
  intro A B hAB
  funext k
  have hk := congrFun hAB k
  exact Prod.ext (Subtype.ext (congrArg (fun x => x.1.val) hk))
    (congrArg (fun y : Q × Fin n => y.2) hk)

@[expose] def restrictComponents {p : ℕ} (h : E ⊆ Q) (A : Idx Q n p → 𝕜) :
    Idx E n p → 𝕜 := A ∘ idxIncl h

theorem arr_restrict_apply {p : ℕ} (h : E ⊆ Q) (A : Idx Q n p → 𝕜)
    (J : Idx E n p) :
    arr (restrictComponents h A) J = arr A (idxIncl h J) := rfl

theorem norm_restrict_le {p : ℕ} (h : E ⊆ Q) (A : Idx Q n p → 𝕜) :
    ‖arr (restrictComponents h A)‖ ≤ ‖arr A‖ := by
  classical
  have he : ‖arr (restrictComponents h A)‖ ^ 2 ≤ ‖arr A‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp_rw [arr_restrict_apply]
    rw [← Finset.sum_image (f := fun J => ‖arr A J‖ ^ 2)
      (g := idxIncl h) (fun _ _ _ _ hh => idxIncl_injective h hh)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  nlinarith [norm_nonneg (arr (restrictComponents h A)), norm_nonneg (arr A)]

section Family

variable {I : Type} [Fintype I] (E : I → Finset (Site t w))
variable (hE : ∀ i, E i ⊆ Q) (hdis : ∀ i j, i ≠ j → Disjoint (E i) (E j))

private def familyIdx (p : ℕ) (J : Σ i : I, Idx (E i) n (p + 1)) : Idx Q n (p + 1) :=
  idxIncl (hE J.1) J.2

include hdis in
omit [Fintype I] in
private theorem familyIdx_injective (p : ℕ) :
    Function.Injective (familyIdx E hE (n := n) p) := by
  rintro ⟨i, A⟩ ⟨j, B⟩ h
  have hh := congrArg (fun J : Idx Q n (p + 1) => (J 0).1.val) h
  change (A 0).1.val = (B 0).1.val at hh
  have hij : i = j := by
    by_contra hne
    exact (Finset.disjoint_left.mp (hdis i j hne)) (A 0).1.property
      (hh.symm ▸ (B 0).1.property)
  subst j
  exact congrArg (Sigma.mk i) (idxIncl_injective (hE i) h)

include hdis in
private theorem sum_restrict_norm_sq (p : ℕ) (A : Idx Q n (p + 1) → 𝕜) :
    (∑ i, ‖arr (restrictComponents (hE i) A)‖ ^ 2) ≤ ‖arr A‖ ^ 2 := by
  classical
  simp_rw [PiLp.norm_sq_eq_of_L2, arr_restrict_apply]
  rw [← Fintype.sum_sigma']
  change (∑ J : Σ i : I, Idx (E i) n (p + 1), ‖arr A (familyIdx E hE p J)‖ ^ 2) ≤ _
  rw [← Finset.sum_image (f := fun J => ‖arr A J‖ ^ 2)
    (g := familyIdx E hE p) (fun _ _ _ _ h => familyIdx_injective E hE hdis p h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

include hdis in
private theorem sum_restrict_inner (A B : Idx Q n 1 → 𝕜)
    (hs : ∀ J, (∀ i, (J 0).1.val ∉ E i) → A J = 0) :
    (∑ i, ⟪arr (restrictComponents (hE i) A), arr (restrictComponents (hE i) B)⟫_𝕜) =
      ⟪arr A, arr B⟫_𝕜 := by
  classical
  simp_rw [PiLp.inner_apply, RCLike.inner_apply, arr_restrict_apply]
  rw [← Fintype.sum_sigma']
  change (∑ J : Σ i : I, Idx (E i) n 1,
    arr B (familyIdx E hE 0 J) * starRingEnd 𝕜 (arr A (familyIdx E hE 0 J))) = _
  rw [← Finset.sum_image (f := fun J : Idx Q n 1 => arr B J * starRingEnd 𝕜 (arr A J))
    (g := familyIdx E hE 0) (fun _ _ _ _ h => familyIdx_injective E hE hdis 0 h)]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro J _ hJ
  have hzero : A J = 0 := by
    apply hs
    intro i hi
    apply hJ
    apply Finset.mem_image.mpr
    let J' : Idx (E i) n 1 := fun k =>
      (⟨(J k).1.val, by rw [show k = 0 from Subsingleton.elim _ _]; exact hi⟩, (J k).2)
    exact ⟨⟨i, J'⟩, Finset.mem_univ _, by funext k; rfl⟩
  simp [arr, hzero]

/-- The part of the smooth dual density on a child, with the child's reduced speed. -/
@[expose] noncomputable def cellDensity {S : Finset (Site t w)} (h : S ⊆ Q) (θ : ℝ)
    (A B : Idx Q n 1 → 𝕜) (D : Idx Q n 2 → 𝕜) : ℝ :=
  2 * RCLike.re ⟪arr (restrictComponents h A), arr (restrictComponents h B)⟫_𝕜 -
    ‖arr (restrictComponents h B)‖ ^ 2 - θ ^ 2 * ‖arr (restrictComponents h D)‖ ^ 2

include hdis in
theorem density_le_cells (θ : I → ℝ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (A B : Idx Q n 1 → 𝕜) (D : Idx Q n 2 → 𝕜)
    (hs : ∀ J, (∀ i, (J 0).1.val ∉ E i) → A J = 0) :
    2 * RCLike.re ⟪arr A, arr B⟫_𝕜 - ‖arr B‖ ^ 2 - ‖arr D‖ ^ 2 ≤
      ∑ i, cellDensity (hE i) (θ i) A B D := by
  have hb := sum_restrict_norm_sq E hE hdis 0 B
  have hd := sum_restrict_norm_sq E hE hdis 1 D
  have hd' : (∑ i, θ i ^ 2 * ‖arr (restrictComponents (hE i) D)‖ ^ 2) ≤
      ∑ i, ‖arr (restrictComponents (hE i) D)‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    have hh : θ i ^ 2 ≤ 1 := by
      nlinarith [(hθ i).1, (hθ i).2, mul_nonneg (hθ i).1 (sub_nonneg.mpr (hθ i).2)]
    simpa using mul_le_mul_of_nonneg_right hh (sq_nonneg ‖arr (restrictComponents (hE i) D)‖)
  have hre : (∑ i, RCLike.re
      ⟪arr (restrictComponents (hE i) A), arr (restrictComponents (hE i) B)⟫_𝕜) =
        RCLike.re ⟪arr A, arr B⟫_𝕜 := by
    change (∑ i, (RCLike.reCLM (K := 𝕜))
      ⟪arr (restrictComponents (hE i) A), arr (restrictComponents (hE i) B)⟫_𝕜) = _
    rw [← map_sum, sum_restrict_inner E hE hdis A B hs, RCLike.reCLM_apply]
  unfold cellDensity
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hre]
  linarith

end Family

end SigmaModel.FormCalc.Subdivision
