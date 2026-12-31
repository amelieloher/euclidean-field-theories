module

public import YMFlow.M3.Proofs.Kernels.SymD
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# l.kernels, helper: matrix-valued symbols

Square complex matrices with the `ℓ^∞`-operator norm (a local instance): a matrix function is in `S^a` iff its
entries are; a coercive matrix (`Re x*Mx ≥ λ|x|²`) is invertible with entries of the inverse at most `λ⁻¹`.
-/

@[expose] public section

noncomputable section

open Set

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

section Mat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The entry `(i,j)` as a continuous linear map. -/
def entL (i j : ι) : Matrix ι ι ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)

/-- The matrix unit as a continuous linear map. -/
def sglL (i j : ι) : ℂ →L[ℝ] Matrix ι ι ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.singleLinearMap ℝ i j)

omit [Fintype ι] in
lemma sglL_apply (i j : ι) (z : ℂ) : sglL i j z = Matrix.single i j z := rfl

lemma IsSy.entry {a : ℝ} {f : (Dir → ℝ) → Matrix ι ι ℂ} (h : IsSy a f) (i j : ι) :
    IsSy a fun k => f k i j :=
  h.clm (entL i j)

lemma IsSy.sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : Type*} (s : Finset κ) {a : ℝ}
    {f : κ → (Dir → ℝ) → F} (h : ∀ i ∈ s, IsSy a (f i)) : IsSy a fun k => ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSy_zero (F := F) a
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isSy_of_entries {a : ℝ} {f : (Dir → ℝ) → Matrix ι ι ℂ} (h : ∀ i j, IsSy a fun k => f k i j) :
    IsSy a f := by
  have e : f = fun k => ∑ i, ∑ j, sglL i j (f k i j) := by
    funext k
    exact Matrix.matrix_eq_sum_single (f k)
  rw [e]
  exact IsSy.sum _ fun i _ => IsSy.sum _ fun j _ => (h i j).clm (sglL i j)

lemma norm_le_of_entries {M : Matrix ι ι ℂ} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i j, ‖M i j‖ ≤ r) :
    ‖M‖ ≤ Fintype.card ι * r := by
  have hc : 0 ≤ (Fintype.card ι : ℝ) * r := by positivity
  have h1 : ∀ i, ∑ j, ‖M i j‖₊ ≤ (Fintype.card ι * r).toNNReal := fun i => by
    have : ∑ j, ‖M i j‖ ≤ Fintype.card ι * r := by
      calc ∑ j, ‖M i j‖ ≤ ∑ _j : ι, r := Finset.sum_le_sum fun j _ => h i j
        _ = _ := by simp
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hc]
    simpa using this
  have h2 := Finset.sup_le (s := Finset.univ) (fun i _ => h1 i)
  rw [← Matrix.linfty_opNNNorm_def M, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hc] at h2
  simpa using h2

/-- **Coercive matrices**: `Re x*Mx ≥ λ|x|²` gives invertibility and `|(M⁻¹)_{ij}| ≤ λ⁻¹`. -/
theorem coercive_inv {M : Matrix ι ι ℂ} {lam : ℝ} (hl : 0 < lam)
    (h : ∀ x : ι → ℂ, lam * ∑ i, ‖x i‖ ^ 2 ≤ (star x ⬝ᵥ Matrix.mulVec M x).re) :
    IsUnit M ∧ ∀ i j, ‖Ring.inverse M i j‖ ≤ lam⁻¹ := by
  have hu : IsUnit M := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    have h0 : Matrix.mulVec M (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    have := h (x - y)
    rw [h0, dotProduct_zero, Complex.zero_re] at this
    have hs : ∑ i, ‖(x - y) i‖ ^ 2 = 0 :=
      le_antisymm (by nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg ‖(x - y) i‖])
        (Finset.sum_nonneg fun i _ => sq_nonneg _)
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖(x - y) i‖).1 hs i (Finset.mem_univ i)
    have : (x - y) i = 0 := by simpa using this
    exact sub_eq_zero.1 this
  refine ⟨hu, fun i j => ?_⟩
  set y : ι → ℂ := fun l => Ring.inverse M l j
  have hMy : Matrix.mulVec M y = Pi.single j 1 := by
    funext l
    have := congrFun (congrFun (Ring.mul_inverse_cancel M hu) l) j
    rw [Matrix.mul_apply] at this
    rw [Matrix.mulVec, dotProduct, this, Matrix.one_apply, Pi.single_apply]
  have hy := h y
  rw [hMy, dotProduct_single, mul_one, Pi.star_apply] at hy
  have hre : (star (y j)).re ≤ ‖y j‖ := by
    rw [show star (y j) = (starRingEnd ℂ) (y j) from rfl, Complex.conj_re]
    exact Complex.re_le_norm _
  have hS : ∀ l, ‖y l‖ ^ 2 ≤ ∑ i, ‖y i‖ ^ 2 := fun l =>
    Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
  have hinv : ∀ u : ℝ, 0 ≤ u → lam * u ≤ 1 → u ≤ lam⁻¹ := fun u hu h1 => by
    calc u = lam⁻¹ * (lam * u) := by field_simp
      _ ≤ lam⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hl.le)
      _ = lam⁻¹ := mul_one _
  have hj : lam * ‖y j‖ ≤ 1 := by
    have h1 : lam * ‖y j‖ ^ 2 ≤ ‖y j‖ := by nlinarith [hS j]
    rcases eq_or_lt_of_le (norm_nonneg (y j)) with h0 | h0
    · rw [← h0]; linarith
    · nlinarith
  have hi : (lam * ‖y i‖) ^ 2 ≤ 1 := by
    have h1 : lam * ‖y i‖ ^ 2 ≤ lam⁻¹ := by nlinarith [hS i, hinv _ (norm_nonneg _) hj]
    calc (lam * ‖y i‖) ^ 2 = lam * (lam * ‖y i‖ ^ 2) := by ring
      _ ≤ lam * lam⁻¹ := mul_le_mul_of_nonneg_left h1 hl.le
      _ = 1 := mul_inv_cancel₀ hl.ne'
  refine hinv _ (norm_nonneg _) ?_
  nlinarith [mul_nonneg hl.le (norm_nonneg (y i))]

/-- The inverse of a coercive matrix function is a symbol of the opposite order. -/
theorem IsSy.inv_coercive {a : ℝ} {f : (Dir → ℝ) → Matrix ι ι ℂ} (hf : IsSy a f) {lam : (Dir → ℝ) → ℝ}
    (hl : ∀ k ∈ Om, 0 < lam k) (hc : ∀ k ∈ Om, ∀ x : ι → ℂ, lam k * ∑ i, ‖x i‖ ^ 2 ≤ (star x ⬝ᵥ Matrix.mulVec (f k) x).re)
    {c0 : ℝ} (hc0 : 0 < c0) (hlb : ∀ k ∈ Om, ‖k‖ ≤ 1 → c0 * ‖k‖ ^ a ≤ lam k) :
    IsSy (-a) fun k => Ring.inverse (f k) := by
  haveI : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.complete ℝ _
  refine hf.inv (fun k hk => (coercive_inv (hl k hk) (hc k hk)).1) ⟨Fintype.card ι * c0⁻¹, fun k hk hk1 => ?_⟩
  have hb := (coercive_inv (hl k hk) (hc k hk)).2
  have hpos : 0 < ‖k‖ ^ a := Real.rpow_pos_of_pos (norm_pos_of_Om hk) a
  refine (norm_le_of_entries (inv_nonneg.2 (hl k hk).le) hb).trans ?_
  have : (lam k)⁻¹ ≤ c0⁻¹ * ‖k‖ ^ (-a) := by
    rw [Real.rpow_neg (norm_nonneg _), ← mul_inv]
    exact inv_anti₀ (by positivity) (hlb k hk hk1)
  calc (Fintype.card ι : ℝ) * (lam k)⁻¹ ≤ Fintype.card ι * (c0⁻¹ * ‖k‖ ^ (-a)) :=
        mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    _ = _ := by ring

end Mat

end YMFlow.M3.Proofs.Kernels
