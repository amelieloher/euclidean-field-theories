module

public import YMFlow.M3.Proofs.Kernels.SymC

/-!
# l.kernels, helper: inverses of symbols

If `f ∈ S^a` takes invertible values on `Om` and `‖f(k)⁻¹‖ ≤ C‖k‖^{-a}`, then `f⁻¹ ∈ S^{-a}`: by induction on the order,
`D^{m+1}(f⁻¹) = D^m(-f⁻¹·Df·f⁻¹)` and the graded Leibniz bound (`syB_bilin`).
-/

@[expose] public section

noncomputable section

open Set

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

section Space

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The bound of order `q`. -/
def SyB (a : ℝ) (f : (Dir → ℝ) → F) (q : ℕ) : Prop :=
  ∃ C : ℝ, ∀ k ∈ Om, ‖k‖ ≤ 1 → ‖iteratedFDerivWithin ℝ q f Om k‖ ≤ C * ‖k‖ ^ (a - q)

lemma SyB.nonneg {a : ℝ} {f : (Dir → ℝ) → F} {q : ℕ} (h : SyB a f q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ∈ Om, ‖k‖ ≤ 1 → ‖iteratedFDerivWithin ℝ q f Om k‖ ≤ C * ‖k‖ ^ (a - q) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, le_max_right _ _, fun k hk hk1 => (hC k hk hk1).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- The graded Leibniz bound for bilinear maps. -/
lemma syB_bilin {a b : ℝ} {f : (Dir → ℝ) → E} {g : (Dir → ℝ) → F} (hf : ContDiffOn ℝ ∞ f Om)
    (hg : ContDiffOn ℝ ∞ g Om) (B : E →L[ℝ] F →L[ℝ] G) {m : ℕ} (hfb : ∀ q ≤ m, SyB a f q)
    (hgb : ∀ q ≤ m, SyB b g q) : ∀ q ≤ m, SyB (a + b) (fun k => B (f k) (g k)) q := by
  intro q hq
  choose C hC0 hC using fun i (hi : i ≤ m) => (hfb i hi).nonneg
  choose D hD0 hD using fun i (hi : i ≤ m) => (hgb i hi).nonneg
  refine ⟨‖B‖ * ∑ i ∈ (Finset.range (q + 1)).attach, (q.choose i : ℝ) *
    C i (by have := Finset.mem_range.1 i.2; omega) * D (q - i) (by omega), fun k hk hk1 => ?_⟩
  refine (B.norm_iteratedFDerivWithin_le_of_bilinear hf hg uniqueDiffOn_Om hk (le_infty q)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (ContinuousLinearMap.opNorm_nonneg B)
  rw [Finset.sum_mul, ← Finset.sum_attach]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi' : (i : ℕ) ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 i.2)
  have h1 := hC i (by omega) k hk hk1
  have h2 := hD (q - i) (by omega) k hk hk1
  have := mul_nonneg (hC0 i (by omega)) (Real.rpow_nonneg (norm_nonneg k) (a - (i : ℕ)))
  calc (q.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f Om k‖ * ‖iteratedFDerivWithin ℝ (q - i) g Om k‖
      ≤ (q.choose i : ℝ) * (C i (by omega) * ‖k‖ ^ (a - (i : ℕ))) *
          (D (q - i) (by omega) * ‖k‖ ^ (b - ((q - i : ℕ) : ℝ))) := by gcongr
    _ = (q.choose i : ℝ) * C i (by omega) * D (q - i) (by omega) *
          (‖k‖ ^ (a - (i : ℕ)) * ‖k‖ ^ (b - ((q - i : ℕ) : ℝ))) := by ring
    _ = _ := by rw [rpow_split hk a b hi']

end Space

section Alg

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

lemma contDiffOn_inverse {f : (Dir → ℝ) → A} (hf : ContDiffOn ℝ ∞ f Om) (hu : ∀ k ∈ Om, IsUnit (f k)) :
    ContDiffOn ℝ ∞ (fun k => Ring.inverse (f k)) Om := fun k hk => by
  have h := contDiffAt_ringInverse (𝕜 := ℝ) (n := ∞) (hu k hk).unit
  rw [IsUnit.unit_spec] at h
  exact h.comp_contDiffWithinAt k (hf k hk)

lemma fderivWithin_inverse {f : (Dir → ℝ) → A} (hf : ContDiffOn ℝ ∞ f Om) (hu : ∀ k ∈ Om, IsUnit (f k))
    {k : Dir → ℝ} (hk : k ∈ Om) :
    fderivWithin ℝ (fun k => Ring.inverse (f k)) Om k =
      -(bL A (Ring.inverse (f k)) (bR A (fderivWithin ℝ f Om k) (Ring.inverse (f k)))) := by
  rw [fderivWithin_of_isOpen isOpen_Om hk, fderivWithin_of_isOpen isOpen_Om hk]
  have hfd : HasFDerivAt f (fderiv ℝ f k) k :=
    ((hf.differentiableOn (by simp) k hk).differentiableAt (isOpen_Om.mem_nhds hk)).hasFDerivAt
  have hinv := hasFDerivAt_ringInverse (𝕜 := ℝ) (hu k hk).unit
  rw [IsUnit.unit_spec] at hinv
  have := hinv.comp k hfd
  rw [show (fun k => Ring.inverse (f k)) = Ring.inverse ∘ f from rfl, this.fderiv, bL_bR_apply]
  have e : (((hu k hk).unit⁻¹ : Aˣ) : A) = Ring.inverse (f k) := by
    rw [← Ring.inverse_unit, IsUnit.unit_spec]
  rw [e, ContinuousLinearMap.neg_comp]

/-- **Inverses** of symbols. -/
theorem IsSy.inv {a : ℝ} {f : (Dir → ℝ) → A} (hf : IsSy a f) (hu : ∀ k ∈ Om, IsUnit (f k))
    (hb : ∃ C0 : ℝ, ∀ k ∈ Om, ‖k‖ ≤ 1 → ‖Ring.inverse (f k)‖ ≤ C0 * ‖k‖ ^ (-a)) :
    IsSy (-a) fun k => Ring.inverse (f k) := by
  have hg := contDiffOn_inverse hf.1 hu
  have hdf : ContDiffOn ℝ ∞ (fun k => fderivWithin ℝ f Om k) Om := hf.1.fderivWithin uniqueDiffOn_Om (by simp)
  have hdfb := hf.fderiv
  suffices h : ∀ m, ∀ q ≤ m, SyB (-a) (fun k => Ring.inverse (f k)) q from ⟨hg, fun q => h q q le_rfl⟩
  intro m
  induction m with
  | zero =>
    intro q hq
    obtain rfl : q = 0 := by omega
    obtain ⟨C0, hC0⟩ := hb
    exact ⟨C0, fun k hk hk1 => by simpa using hC0 k hk hk1⟩
  | succ m ih =>
    intro q hq
    rcases Nat.lt_or_ge q (m + 1) with h | h
    · exact ih q (by omega)
    obtain rfl : q = m + 1 := by omega
    have h1 := syB_bilin hdf hg (bR A) (a := a - 1) (b := -a) (m := m) (fun q _ => hdfb.2 q) ih
    have hR : ContDiffOn ℝ ∞ (fun k => bR A (fderivWithin ℝ f Om k) (Ring.inverse (f k))) Om :=
      (bR A).isBoundedBilinearMap.contDiff.comp_contDiffOn (hdf.prodMk hg)
    have h2 := syB_bilin hg hR (bL A) (a := -a) (b := a - 1 + -a) (m := m) ih h1
    obtain ⟨C, hC⟩ := h2 m le_rfl
    refine ⟨C, fun k hk hk1 => ?_⟩
    rw [← norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_Om hk]
    rw [iteratedFDerivWithin_congr (fun k hk => fderivWithin_inverse hf.1 hu hk) hk,
      show (fun k => -(bL A (Ring.inverse (f k)) (bR A (fderivWithin ℝ f Om k) (Ring.inverse (f k))))) =
        -(fun k => bL A (Ring.inverse (f k)) (bR A (fderivWithin ℝ f Om k) (Ring.inverse (f k)))) from rfl,
      iteratedFDerivWithin_neg_apply uniqueDiffOn_Om hk, norm_neg]
    refine (hC k hk hk1).trans (le_of_eq ?_)
    congr 2; push_cast; ring

end Alg

end YMFlow.M3.Proofs.Kernels
